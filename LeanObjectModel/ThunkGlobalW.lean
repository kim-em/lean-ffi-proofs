/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ThunkGlobalX

/-!
# Cached gets that ask each premise only where it is used (THUNK-GLOBAL-W)

The frames of `lean_thunk_get` (`ThunkGetAny`) and `lean_thunk_get_own`
(`ThunkGetOwn`) in `GlobalFrame.lean` and `ThunkGlobalX.lean` ask every
premise whether or not the thunk is forced. A forced thunk's get runs no
code: its value is read with no effect (`ThunkGetAny.of_forced`), and
`lean_thunk_get_own` then increments it, which needs only the layout and
the counts at the entry (`ThunkGetOwn.heapFrame_forced`). The forms here,
under new names (suffix `W`), ask every premise their cached path does not
use only of an unforced thunk, through one premise `hU` gated on the
thunk's lookup at `[0, c]`, in `ThunkKeptOff`'s style. The old names are
unchanged.

- **`ThunkGetAny`**: the cached path uses no premise, so all of them are
  in `hU`: the table's legality, `E.Packable`, the codes' globals among the
  roots, the roots held outside, the base bound, the devices of the
  exchange forms, the layout (`ReadsLaid`), `R t`, `CallGlobal`,
  `CallReads` and `ThunkKeptOff`.
- **`ThunkGetOwn`**: the cached path uses the layout and the entry's
  `CallGlobal` (for the increment), or, in the `_inv` forms, the layout
  and what builds `CallGlobal` (the invariant, the skips, the counts in
  range); those stay ungated, the rest is in `hU`.
- **Devices**: the Kept device (`CodeSpecs.SwapsKeepKept`) is in `hU` on
  every exchange form but `ThunkGetOwn.keeps_repr_global_orW`, the frame
  device (`CodeSpecs.SwapsUnprotectedLaid`) on the full frames only, as on
  the forms they strengthen. The footprint premises of the representation
  forms are not gated: they are the caller's, not a code's.
  `ThunkGetOwn.keeps_repr_global_orW` gates each disjunct's code fact (the
  Kept device, the table legal at the layout) in that disjunct, on the
  same lookup, not in `hU`.

Each conclusion is its old name's. On an unforced thunk, `hU` with the
ungated premises (and, for `keeps_repr_global_orW`, the chosen disjunct's
gated code fact) is the old name's premises, so each `W` form implies its
old name.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

section ThunkW

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat} {resv : List (Nat × Nat)}

/-- A get's thunk, at its lookup: forced (`v ≠ 0`) or unforced. -/
theorem ThunkGetAny.lookup {S : CodeSpecs} {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    ∃ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) := by
  obtain ⟨hdr, size, v, c, hth, -⟩ := h
  exact ⟨hdr, size, v, c, hth⟩

/-! ### Without exchanges -/

/-- **`lean_thunk_get` keeps the caller's part off the thunk, every
premise asked only of an unforced thunk** (`ThunkGetAny.globalFrame`; a
forced thunk's value is read with no effect, `ThunkGetAny.of_forced`). -/
theorem ThunkGetAny.globalFrameW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaid E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ (CallState.entry [] V rd).ReadsLaid A R resv ∧ R t ∧
      CallGlobal ext L D (CallState.entry [] V rd) K ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, v, c, hth⟩ := h.lookup
  by_cases hv : v = 0
  · subst hv
    obtain ⟨hS, hpk, hSG, hG, hB, hW, hRt, hC, hR, hoff⟩ := hU hdr size c hth
    exact ThunkGetAny.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff h
  · obtain ⟨rfl, rfl⟩ := ThunkGetAny.of_forced hth hv h
    exact HeapFrame.refl _ _ _ _

/-- **`lean_thunk_get_own` keeps the caller's part off the thunk, the
premises its cached path does not use asked only of an unforced thunk**
(`ThunkGetOwn.globalFrame`; a forced thunk's owned get keeps the frame on
any objects, `ThunkGetOwn.heapFrame_forced`, from the layout and
`CallGlobal`). -/
theorem ThunkGetOwn.globalFrameW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaid E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ R t ∧ CallReads R B L D (CallState.entry [] V rd) ∧
      ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨hdr, size, v, c, hth⟩ := hget.lookup
  by_cases hv : v = 0
  · subst hv
    obtain ⟨hS, hpk, hSG, hG, hB, hRt, hR, hoff⟩ := hU hdr size c hth
    exact ThunkGetOwn.globalFrame hS hpk hSG hG hB hW hRt hC hR hoff ⟨V₁, rd₁, hget, hinc⟩
  · exact ThunkGetOwn.heapFrame_forced hW hC hth hv ⟨V₁, rd₁, hget, hinc⟩

/-- The entry state over the global invariant (`CallGlobal.entry_laid`). -/
theorem CallGlobal.entry_thunk {V : AllocView} {rd : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc) :
    CallGlobal ext L D (CallState.entry [] V rd) K :=
  CallGlobal.entry_laid hW (h.congr_held fun q => by
    show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange

/-- **`lean_thunk_get_own` keeps the caller's part off the thunk, from
the global invariant, the premises its cached path does not use asked only
of an unforced thunk** (`ThunkGetOwn.globalFrame_inv`); a forced thunk's
keeps the whole frame (`ThunkGetOwn.heapFrame_forced`). -/
theorem ThunkGetOwn.globalFrame_invW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaid E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ R t ∧ CallReads R B L D (CallState.entry [] V rd) ∧
      ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' ∧
      ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
        GlobalFrame ext L resv V rd V' rd' := by
  have hC := CallGlobal.entry_thunk hW h hK hrange
  exact ⟨ThunkGetOwn.globalFrameW hW hC hU hg,
    fun _ _ _ _ ht hv => ThunkGetOwn.heapFrame_forced hW hC ht hv hg⟩

/-! ### With ref exchanges: the full frames -/

/-- **`lean_thunk_get` with ref exchanges keeps the caller's part off the
thunk, every premise asked only of an unforced thunk**
(`ThunkGetAny.globalFrameX`). -/
theorem ThunkGetAny.globalFrameXW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧
      CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D ∧
      (CallState.entry [] V rd).ReadsLaid A R resv ∧ R t ∧
      CallGlobal ext L D (CallState.entry [] V rd) K ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, v, c, hth⟩ := h.lookup
  by_cases hv : v = 0
  · subst hv
    obtain ⟨hS, hpk, hSG, hG, hB, hsw, hKu, hW, hRt, hC, hR, hoff⟩ := hU hdr size c hth
    exact ThunkGetAny.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff h
  · obtain ⟨rfl, rfl⟩ := ThunkGetAny.of_forced hth hv h
    exact HeapFrame.refl _ _ _ _

/-- **`lean_thunk_get_own` with ref exchanges keeps the caller's part off
the thunk, the premises its cached path does not use asked only of an
unforced thunk** (`ThunkGetOwn.globalFrameX`). -/
theorem ThunkGetOwn.globalFrameXW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧
      CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D ∧ R t ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨hdr, size, v, c, hth⟩ := hget.lookup
  by_cases hv : v = 0
  · subst hv
    obtain ⟨hS, hpk, hSG, hG, hB, hsw, hKu, hRt, hR, hoff⟩ := hU hdr size c hth
    exact ThunkGetOwn.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff
      ⟨V₁, rd₁, hget, hinc⟩
  · exact ThunkGetOwn.heapFrame_forced hW hC hth hv ⟨V₁, rd₁, hget, hinc⟩

/-- **`lean_thunk_get_own` with ref exchanges keeps the caller's part off
the thunk, from the global invariant, the premises its cached path does
not use asked only of an unforced thunk** (`ThunkGetOwn.globalFrame_invX`). -/
theorem ThunkGetOwn.globalFrame_invXW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧
      CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D ∧ R t ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' ∧
      ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
        GlobalFrame ext L resv V rd V' rd' := by
  have hC := CallGlobal.entry_thunk hW h hK hrange
  exact ⟨ThunkGetOwn.globalFrameXW hW hC hU hg,
    fun _ _ _ _ ht hv => ThunkGetOwn.heapFrame_forced hW hC ht hv hg⟩

/-! ### With ref exchanges: the cut frames -/

/-- **`lean_thunk_get` with ref exchanges keeps a cut frame off the
thunk, every premise asked only of an unforced thunk**
(`ThunkGetAny.globalFrame_cut`). -/
theorem ThunkGetAny.globalFrame_cutW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧
      (CallState.entry [] V rd).ReadsLaid A R resv ∧ R t ∧
      CallGlobal ext L D (CallState.entry [] V rd) K ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
      V rd V' rd' := by
  obtain ⟨hdr, size, v, c, hth⟩ := h.lookup
  by_cases hv : v = 0
  · subst hv
    obtain ⟨hS, hpk, hSG, hG, hB, hsw, hW, hRt, hC, hR, hoff⟩ := hU hdr size c hth
    exact ThunkGetAny.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff h
  · obtain ⟨rfl, rfl⟩ := ThunkGetAny.of_forced hth hv h
    exact HeapFrameCut.refl _ _ _ _ _

/-- **`lean_thunk_get_own` with ref exchanges keeps a cut frame off the
thunk, the premises its cached path does not use asked only of an
unforced thunk** (`ThunkGetOwn.globalFrame_cut`); a forced thunk's owned
get keeps the frame on the cut part through its full frame
(`ThunkGetOwn.heapFrame_forced`, `HeapFrame.cut`). -/
theorem ThunkGetOwn.globalFrame_cutW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧ R t ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
      V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨hdr, size, v, c, hth⟩ := hget.lookup
  by_cases hv : v = 0
  · subst hv
    obtain ⟨hS, hpk, hSG, hG, hB, hsw, hRt, hR, hoff⟩ := hU hdr size c hth
    exact ThunkGetOwn.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff
      ⟨V₁, rd₁, hget, hinc⟩
  · obtain ⟨X, hX⟩ := hW.laidOff
    exact HeapFrame.cut (P' := GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap)
      (fun _ h => h) (fun c o ho => (hX.1.ok ho).2)
      (ThunkGetOwn.heapFrame_forced hW hC hth hv ⟨V₁, rd₁, hget, hinc⟩)

/-- **`lean_thunk_get_own` with ref exchanges keeps a cut frame off the
thunk, from the global invariant, the premises its cached path does not
use asked only of an unforced thunk** (`ThunkGetOwn.globalFrame_inv_cut`);
a forced thunk's keeps the whole frame (`ThunkGetOwn.heapFrame_forced`). -/
theorem ThunkGetOwn.globalFrame_inv_cutW {S : CodeSpecs} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧ R t ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
        V rd V' rd' ∧
      ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
        GlobalFrame ext L resv V rd V' rd' := by
  have hC := CallGlobal.entry_thunk hW h hK hrange
  exact ⟨ThunkGetOwn.globalFrame_cutW hW hC hU hg,
    fun _ _ _ _ ht hv => ThunkGetOwn.heapFrame_forced hW hC ht hv hg⟩

end ThunkW

/-! ### Representations kept -/

/-- **A representation the caller holds survives `lean_thunk_get_own`,
the premises the cached path does not use asked only of an unforced
thunk** (`ThunkGetOwn.globalFrameW`; as `ThunkGetOwn.keeps_repr_global`). -/
theorem ThunkGetOwn.keeps_repr_globalW {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
    {D : List Nat} {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaid E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ R t ∧ CallReads R B L D (CallState.entry [] V rd) ∧
      ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (ThunkGetOwn.globalFrameW hW hC hU h) hfp hx

/-- **And with ref exchanges** (`ThunkGetOwn.globalFrameXW`; as
`ThunkGetOwn.keeps_repr_globalX`). -/
theorem ThunkGetOwn.keeps_repr_globalXW {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
    {D : List Nat} {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧
      CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D ∧ R t ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (ThunkGetOwn.globalFrameXW hW hC hU h) hfp hx

/-- **And with ref exchanges, no premise on the exchanged refs**
(`ThunkGetOwn.globalFrame_cutW`; as `ThunkGetOwn.keeps_repr_global_cut`):
the footprint premise excluding the entry's refs is not gated. -/
theorem ThunkGetOwn.keeps_repr_global_cutW {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
    {D : List Nat} {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ CodeSpecs.SwapsKeepKept (A := A) S B L D ∧ R t ∧
      CallReads R B L D (CallState.entry [] V rd) ∧ ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a →
      GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap a ∧ ¬ IsRefAt V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrameCut.keeps_repr (ThunkGetOwn.globalFrame_cutW hW hC hU h) hfp hx

/-- **And by either route** (as `ThunkGetOwn.keeps_repr_global_or`): the
cut one (`ThunkGetOwn.keeps_repr_global_cutW`) or the exchange-free one
(`ThunkGetOwn.keeps_repr_globalW`), each disjunct's code fact (the Kept
device, the table legal at the layout) asked only of an unforced thunk, its
footprint premise not gated. -/
theorem ThunkGetOwn.keeps_repr_global_orW {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight}
    {D : List Nat} {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hU : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      CodeSpecs.LegalLaidX E S ∧ E.Packable ∧
      (∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) ∧ (∀ g, R g → 0 < ext g) ∧
      (∀ q, B q ≤ ext q) ∧ R t ∧ CallReads R B L D (CallState.entry [] V rd) ∧
      ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hor : ((∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
        CodeSpecs.SwapsKeepKept (A := A) S B L D) ∧ ∀ a, Footprint V.heap w a →
      GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap a ∧ ¬ IsRefAt V.heap a) ∨
      ((∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
        CodeSpecs.LegalLaid E S) ∧ ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a))
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  rcases hor with ⟨hsw, hfp⟩ | ⟨hL, hfp⟩
  · refine ThunkGetOwn.keeps_repr_global_cutW (B := B) hW hC (fun hdr size c ht => ?_) h hfp hx
    obtain ⟨hS, hpk, hSG, hG, hB, hRt, hR, hoff⟩ := hU hdr size c ht
    exact ⟨hS, hpk, hSG, hG, hB, hsw hdr size c ht, hRt, hR, hoff⟩
  · refine ThunkGetOwn.keeps_repr_globalW (B := B) hW hC (fun hdr size c ht => ?_) h hfp hx
    obtain ⟨-, hpk, hSG, hG, hB, hRt, hR, hoff⟩ := hU hdr size c ht
    exact ⟨hL hdr size c ht, hpk, hSG, hG, hB, hRt, hR, hoff⟩

end LeanObjectModel
