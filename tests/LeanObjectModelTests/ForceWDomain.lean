/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnForce

/-!
# `ThunkGetOwnDomW` and the `ThunkGetOwn` `…W` forms, on small heaps

Witnesses for FORCE-W-DOMAIN's localizations. In each run witness the
merged premise the localization replaces is false while the new form
still gives its run; the domain-level ones compare the merged and the
new domains, or the new domain's two increment protections, on a state:
- **The forcing's premises, cached** (`ThunkGetOwn.ownRunW`,
  `ThunkGetOwn.ownRunLentW`). `cs` is a thunk forced to `box 0`, held by
  a thread but neither by the call nor by its frame. `Q₀` protects an
  absent address, so the discipline fails (`cs_not_disc`). The thunk
  is not protected (`¬ Q₀ t`) and has no frame loan (`hf₀ t = 0`). The
  merged `ThunkGetOwn.ownRun` asks all three of these, and
  `ThunkGetOwn.ownRunLent` asks the discipline and the loan. The `…W`
  forms ask the invariant alone, which holds.
- **A field's parent reach, cached** (`ThunkGetOwn.ownRunFieldW`).
  `fs` is a chain `R → Z → T` in which only `R` is held, by the
  caller's frame, `Q` is empty and `T` is cached at `box 0`. There is
  no protected path to `Z` (`fs_no_path`), and `Z` is neither held nor
  protected. The merged `ThunkGetOwn.ownRunField` and its `_direct`
  form ask for one or the other. The `…W` form asks `Z`'s reach, which
  holds through `R`'s edge, and returns that reach and the edge to `T`.
- **The scalar guard** (domain-level). A thunk cached at `box 0 = 1`
  sits beside an object at address 1 with a positive count, and `Q 1`
  holds. `ThunkGetOwnDom`'s cached clause fails (`scalar_old_fails`)
  and `ThunkGetOwnDomW`'s holds (`scalar_new_holds`).
- **The self-result** (domain-level). A thunk caches itself at a
  positive count, under `Q t`. The field and frame-lent domain
  (`Qinc = Q`) rejects it (`self_field_fails`), which is why those
  forms need no `¬ Q t` for a cached read. The plain domain (`Qinc`
  is `Q` but the thunk) admits it (`self_plain_holds`).
- **`IncCountApart`** (`ThunkGetOwn.ownRunW`). A cached persistent
  result has its count word overlapped by a pending block. The merged
  increment's `CountApart` fails (`ps_not_countApart`), but
  `IncCountApart` holds, since the count is only read, and the run
  acquires the reference. At an active count just above
  `LEAN_RC_STICKY`, with the same overlap and the invariant kept, a
  drop leaves the count (`as_countWord`) but an increment writes it,
  and `IncCountApart` fails (`as_not_incApart`).
- **The selected return** (`ThunkGetOwn.ownRunW`). A closure's code has
  two legal returns: its protected capture `K`, or a fresh `B` it
  publishes. The merged domain fails on the return of `K`
  (`sel_old_fails`). The selected domain is met at `B`, where the run
  exists, and refused at `K` (`sel_K_fails`), whose forcing alone runs.
- **A cached read with the thunk protected** (`ThunkGetOwn.ownRunLentW`):
  `cs` under `Q t`; the merged lent form's `¬ Q t` fails, the run exists.
- **The cached result is the parent** (`ThunkGetOwn.ownRunFieldW`,
  `ThunkGetOwn.ownRunField_directW`): a scalar result at the parent's
  address (a parent at address 1), where `hzr` supplies the reach; and
  a heap result that is the parent, where `hzr`'s guard is false and
  `hreach` supplies it.
- **The shared forms' continuation** (domain-level, pointwise): the
  result's marking set avoids `Q` where `ResultPrivate` fails.
- **A raw-block initialization refused by `LiftStepOK`** (LIFT-HP-RELAX):
  a `CallStep.init` that writes, of a block that is raw and pending,
  while the call holds a protected count-1 object at an aligned address
  (`iS_init`, `iS_liftStepOK_fails`); pointwise only, the full
  liftability witness being LIFT-HP-RELAX's acceptance test.

Guards that are localized but have no strictness witness. For each, the
form shows only that the premise is not needed on the other branch:
- `hinv`, the entry invariant, asked of a cached read: a cached state
  need not meet it, but the cached branch's increment requires it, and
  on the forced branch it follows from `hforce`'s discipline, so the
  guard drops nothing either branch could do without;
- `hzr`'s unforced side: where the thunk is unforced, the parent's
  reach follows from `hpath` and the edge
  (`Discipline.fieldPath_of_rely`), so asking it there would be
  implied, not stronger;
- the shared forms' `hsc` (`ThunkGetOwn.ownRunFieldSharedW`,
  `ownRunFieldSharedIncW`, `ownRunLentSharedIncW`): the scalar word
  bound is derived (`ApplyAux.nestRunWord`), so the merged premise is
  implied, and those forms drop it rather than guard it;
- `hu'`: it was already asked only of an unforced thunk in the merged
  field and lent forms, and is unchanged here.
-/

namespace LeanObjectModelTests.ForceWDomain

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv LeanObjectModelTests.OwnForce

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A thunk cached at a scalar, held by another thread -/

/-- The thunk, forced to `box 0`, its closure slot cleared. -/
def csT : Obj := (tHdr, .sealed .thunk 24 [box 0, 0])

def csl : List (Nat × Obj) := [(0x40, csT)]

def csV : AllocView := ⟨.ofList csl, [], [(0x40, 24)]⟩

def csrd : ByteReader := readerOf csl

/-- Its one reference, a thread's: neither the call's (`mine = 0`) nor its frame's (`hf₀ = 0`). -/
def csheld : Nat → Nat := heldOf [(0x40, 1)]

def cs : RunState := ⟨⟨csV, csrd, csheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

/-- An absent address protected: the discipline fails. -/
def Q₀ : Nat → Prop := fun q => q = 0x1000

/-- No frame loan. -/
def hf₀ : Nat → Nat := fun _ => 0

theorem cs_heap : cs.g.V.heap 0x40 = some csT := rfl

theorem cs_cached {hdr : ObjHdr} {size v c : Nat}
    (h : cs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c])) : v = box 0 := by
  rw [cs_heap] at h; cases h; rfl

theorem cs_not_unforced : ¬ ∃ hdr size c, cs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [0, c]) :=
  fun ⟨_, _, _, h⟩ => absurd (cs_cached h) (by decide)

theorem cs_not_heap : ¬ ∃ hdr size v c, cs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c]) ∧
    v ≠ 0 ∧ ¬ IsScalar v :=
  fun ⟨_, _, _, _, h, _, hs⟩ => hs (cs_cached h ▸ box_isScalar 0)

theorem cs_inv : cs.g.Inv :=
  show GlobalInv csV csheld [] [] from ⟨globalCount_of_check (l := csl) (by decide), fun _ h => by cases h⟩

theorem cs_not_disc : ¬ Discipline Q₀ hf₀ cs :=
  fun hd => absurd (hd.present 0x1000 rfl) (by decide)

theorem cs_get (E : RuntimeEnv A) : ThunkGetAny mSpecs E 0x40 cs.g.V cs.g.rd (.ok (box 0, csV, csrd)) :=
  ⟨tHdr, 24, box 0, 0, rfl, by
    rw [iteF (show box 0 ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩

theorem cs_inc : Inc (box 0) csV csrd (.ok (csV, csrd)) := by
  simp [Inc, box_isScalar]

/-- `ThunkGetOwnDomW` at the cached scalar, for any protections: the
forcing's domain vacuous (the thunk forced), the clause guarded by the
scalar. -/
theorem cs_dom (E : RuntimeEnv A) (Qinc Q : Nat → Prop) (hf : Nat → Nat) :
    ThunkGetOwnDomW A [] Qinc Q hf mSpecs E cs 0x40 (box 0) csV :=
  ⟨fun hdr size c ht => absurd ⟨hdr, size, c, ht⟩ cs_not_unforced, fun hs => absurd (box_isScalar 0) hs⟩

/-- **`ThunkGetOwn.ownRunW` on a cached read, with none of the forcing's
premises**: no discipline (`cs_not_disc`), `¬ Q₀ t`, `hf₀ t = 0`; the
run is the read and the scalar's no-op increment. -/
example (E : RuntimeEnv A) : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A [] (fun a => Q₀ a ∧ a ≠ 0x40) Q₀ hf₀) (OtherStep A [] Q₀ hf₀) c p cs u ∧
        u.g.V = csV ∧ u.g.Inv) ∧
    ¬ Discipline Q₀ hf₀ cs ∧ ¬ Q₀ 0x40 ∧ ¬ 1 ≤ hf₀ 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -, -, -, hi, -⟩ :=
    ThunkGetOwn.ownRunW (A := A) (Ψ := []) cs (cs_get E) cs_inc (cs_dom E _ Q₀ hf₀)
      (GState.callIdle_nil rfl) (fun h => absurd h cs_not_unforced) (fun _ => cs_inv)
      (fun h => absurd h cs_not_heap) (fun h => absurd h cs_not_heap)
      (fun h => absurd h cs_not_unforced) (fun h => absurd h cs_not_unforced)
  exact ⟨⟨c, p, u, hrun, hV, hi⟩, cs_not_disc, by unfold Q₀; decide, by unfold hf₀; decide⟩

/-- **`ThunkGetOwn.ownRunLentW` on a cached read, with no discipline and
no frame loan**: the merged `ThunkGetOwn.ownRunLent` asks both. -/
example (E : RuntimeEnv A) : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A [] Q₀ hf₀) (OtherStep A [] Q₀ hf₀) c p cs u ∧ u.g.V = csV ∧ u.g.Inv) ∧
    ¬ Discipline Q₀ hf₀ cs ∧ ¬ 1 ≤ hf₀ 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -, -, -, hi, -⟩ :=
    ThunkGetOwn.ownRunLentW (A := A) (Ψ := []) cs (cs_get E) cs_inc (cs_dom E Q₀ Q₀ hf₀)
      (GState.callIdle_nil rfl) (fun h => absurd h cs_not_unforced) (fun _ => cs_inv)
      (fun h => absurd h cs_not_heap) (fun h => absurd h cs_not_heap)
      (fun h => absurd h cs_not_unforced) (fun h => absurd h cs_not_unforced)
      (fun h => absurd h cs_not_unforced)
  exact ⟨⟨c, p, u, hrun, hV, hi⟩, cs_not_disc, by unfold hf₀; decide⟩

/-! ## A field's parent reached, neither held nor protected -/

/-- The parent `Z`, its one field the thunk. -/
def fZ : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

/-- The root `R`, its one field `Z`. -/
def fR : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x200] [])

def fl : List (Nat × Obj) := [(0x40, csT), (0x200, fZ), (0x400, fR)]

def fV : AllocView := ⟨.ofList fl, [], [(0x40, 24), (0x200, 16), (0x400, 16)]⟩

def frd : ByteReader := readerOf fl

/-- The caller's frame's reference, to `R` alone. -/
def fheld : Nat → Nat := heldOf [(0x400, 1)]

def fs : RunState := ⟨⟨fV, frd, fheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

/-- Nothing protected. -/
def fQ : Nat → Prop := fun _ => False

theorem fs_heap : fs.g.V.heap 0x40 = some csT := rfl

theorem fs_cached {hdr : ObjHdr} {size v c : Nat}
    (h : fs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c])) : v = box 0 := by
  rw [fs_heap] at h; cases h; rfl

theorem fs_not_unforced : ¬ ∃ hdr size c, fs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [0, c]) :=
  fun ⟨_, _, _, h⟩ => absurd (fs_cached h) (by decide)

theorem fs_not_heap : ¬ ∃ hdr size v c, fs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c]) ∧
    v ≠ 0 ∧ ¬ IsScalar v :=
  fun ⟨_, _, _, _, h, _, hs⟩ => hs (fs_cached h ▸ box_isScalar 0)

theorem fs_inv : fs.g.Inv :=
  show GlobalInv fV fheld [] [] from ⟨globalCount_of_check (l := fl) (by decide), fun _ h => by cases h⟩

theorem fs_edge : fs.g.OwnsEdge 0x200 0x40 := ⟨fZ, rfl, by decide⟩

/-- `Z` reached by the call, through the frame's `R` and `R`'s edge. -/
theorem fs_reach : CallAccessible fheld fs 0x200 :=
  .edge (.root (.inl (by decide))) (show fs.g.V.heap 0x400 = some fR from rfl) (by decide) trivial

/-- With nothing protected there is no protected path, to `Z` or anything. -/
theorem fs_no_path {z : Nat} :
    ¬ OwnedReach fs.g.V.heap fs.g.L fQ (fun a => fQ a ∧ 0 < fs.mine a + fheld a) z := by
  intro h
  cases h with
  | root h => exact h.1
  | edge _ _ _ hp => exact hp

theorem fs_get (E : RuntimeEnv A) : ThunkGetAny mSpecs E 0x40 fs.g.V fs.g.rd (.ok (box 0, fV, frd)) :=
  ⟨tHdr, 24, box 0, 0, rfl, by
    rw [iteF (show box 0 ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩

theorem fs_inc : Inc (box 0) fV frd (.ok (fV, frd)) := by
  simp [Inc, box_isScalar]

/-- **`ThunkGetOwn.ownRunFieldW` on a cached read whose parent is only
reached**: no protected path to `Z` (`fs_no_path`, the merged
`ThunkGetOwn.ownRunField`'s `hpath`), `Z` neither held nor protected
(the merged `_direct` form's `hz`, `hqz`); the run keeps `Z`'s reach and
its edge to the thunk. -/
example (E : RuntimeEnv A) : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A [] fQ fheld) (OtherStep A [] fQ fheld) c p fs u ∧ u.g.V = fV ∧
        CallAccessible fheld u 0x200 ∧ u.g.OwnsEdge 0x200 0x40) ∧
    ¬ OwnedReach fs.g.V.heap fs.g.L fQ (fun a => fQ a ∧ 0 < fs.mine a + fheld a) 0x200 ∧
    ¬ (0 < fs.mine 0x200 + fheld 0x200) ∧ ¬ fQ 0x200 := by
  have hdom : ThunkGetOwnDomW A [] fQ fQ fheld mSpecs E fs 0x40 (box 0) fV :=
    ⟨fun hdr size c ht => absurd ⟨hdr, size, c, ht⟩ fs_not_unforced, fun hs => absurd (box_isScalar 0) hs⟩
  obtain ⟨c, p, u, hrun, hV, -, -, -, -, -, -, -, -, hz, he⟩ :=
    ThunkGetOwn.ownRunFieldW (A := A) (Ψ := []) fs (fs_get E) fs_inc hdom (GState.callIdle_nil rfl)
      (fun h => absurd h fs_not_unforced) (fun _ => fs_inv)
      (fun h => absurd h fs_not_heap) (fun h => absurd h fs_not_heap)
      (fun h => absurd h fs_not_unforced) (fun _ _ => fs_reach) fs_edge
      (fun h => absurd h fs_not_unforced) (fun h => absurd h fs_not_unforced)
  exact ⟨⟨c, p, u, hrun, hV, hz, he⟩, fs_no_path, by decide, id⟩

/-! ## The scalar guard -/

/-- An object at address 1, `box 0`'s word, at a positive count. -/
def one : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def gV₁ : AllocView := ⟨.ofList [(0x40, csT), (1, one)], [], []⟩

def gs₁ : RunState := ⟨⟨gV₁, readerOf [], fun _ => 0, [], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

/-- Address 1 protected. -/
def Q₁ : Nat → Prop := fun q => q = 1

/-- The merged domain asks its clause of the cached word `1` whatever it
is, and fails on the object there. -/
theorem scalar_old_fails (E : RuntimeEnv A) (hf : Nat → Nat) :
    ¬ ThunkGetOwnDom A [] Q₁ hf mSpecs E gs₁ 0x40 := fun h =>
  absurd ((h tHdr 24 (box 0) 0 rfl).2 (by decide) rfl (by decide) one rfl) (by decide)

/-- `ThunkGetOwnDomW` guards its clause by the scalar: met. -/
theorem scalar_new_holds (E : RuntimeEnv A) (hf : Nat → Nat) :
    ThunkGetOwnDomW A [] Q₁ Q₁ hf mSpecs E gs₁ 0x40 (box 0) gV₁ := by
  refine ⟨fun hdr size c ht => ?_, fun hs => absurd (box_isScalar 0) hs⟩
  have ht' : gs₁.g.V.heap 0x40 = some csT := rfl
  rw [ht'] at ht; cases ht

/-! ## The self-result -/

/-- A thunk whose cached value is itself, at count 1. -/
def selfT : Obj := (tHdr, .sealed .thunk 24 [0x40, 0])

def sV : AllocView := ⟨.ofList [(0x40, selfT)], [], []⟩

def ss : RunState := ⟨⟨sV, readerOf [], fun _ => 0, [], [], [], [], [], [], []⟩, fun _ => 0,
  fun _ => False, fun _ => False, none⟩

/-- The thunk protected. -/
def Qs : Nat → Prop := fun q => q = 0x40

/-- The field and frame-lent domain (`Qinc = Q`) rejects a cached result
that is the protected thunk at a positive count: those forms ask no
`¬ Q t` of a cached read. -/
theorem self_field_fails (E : RuntimeEnv A) (hf : Nat → Nat) :
    ¬ ThunkGetOwnDomW A [] Qs Qs hf mSpecs E ss 0x40 0x40 sV := fun h =>
  absurd (h.2 (by decide) rfl selfT rfl) (by decide)

/-- The plain domain (`Qinc` is `Q` but the thunk, `ThunkGetOwn.ownRunW`)
admits it: the frame-lent thunk is the call's own to increment. -/
theorem self_plain_holds (E : RuntimeEnv A) (hf : Nat → Nat) :
    ThunkGetOwnDomW A [] (fun a => Qs a ∧ a ≠ 0x40) Qs hf mSpecs E ss 0x40 0x40 sV := by
  refine ⟨fun hdr size c ht => ?_, fun _ hq => absurd rfl hq.2⟩
  have ht' : ss.g.V.heap 0x40 = some selfT := rfl
  rw [ht'] at ht; cases ht

/-! ## `IncCountApart`: an increment that writes no count

`ThunkGetOwn.ownRunW`'s cached increment asks the result's count bytes
apart from everything else only where the increment changes the count
(`IncCountApart`), where the merged `OwnStepM.incRun` asked it always
(`AllocView.CountApart`). -/

/-- A persistent object, the cached value, its count word overlapped by a pending block. -/
def pO : Obj := (⟨0, 8, 0, 0⟩, .ctor [] [])

def pl : List (Nat × Obj) := [(0x40, gT), (0x80, pO)]

def pV : AllocView := ⟨.ofList pl, [(0x80, 4)], [(0x40, 24)]⟩

def prd : ByteReader := readerOf pl

def pheld : Nat → Nat := heldOf [(0x40, 1)]

def ps : RunState := ⟨⟨pV, prd, pheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

theorem ps_heap : ps.g.V.heap 0x40 = some gT := rfl

theorem ps_cached {hdr : ObjHdr} {size v c : Nat}
    (h : ps.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c])) : v = 0x80 := by
  rw [ps_heap] at h; cases h; rfl

theorem ps_not_unforced : ¬ ∃ hdr size c, ps.g.V.heap 0x40 = some (hdr, .sealed .thunk size [0, c]) :=
  fun ⟨_, _, _, h⟩ => absurd (ps_cached h) (by decide)

theorem ps_inv : ps.g.Inv :=
  show GlobalInv pV pheld [] [] from ⟨globalCount_of_check (l := pl) (by decide), fun _ h => by cases h⟩

/-- The merged increment's premise fails: the pending block overlaps the count word. -/
theorem ps_not_countApart : ¬ ps.g.V.CountApart 0x80 :=
  fun h => absurd (h.2.1 (0x80, 4) List.mem_cons_self) (by decide)

theorem ps_countWord : CountWordAt A ps.g.V ps.g.rd 0x80 :=
  ⟨pO, rfl, by decide, by unfold RcRange; decide, by decide, by decide, fun h => absurd (by decide) h⟩

theorem ps_incApart : IncCountApart ps.g.V 0x80 := fun o ho h => by
  rw [show ps.g.V.heap 0x80 = some pO from rfl] at ho; cases ho; exact absurd (by decide) h

theorem ps_reach : CallAccessible (fun _ => 0) ps 0x80 :=
  .root (.inr ⟨⟨pO, rfl, rfl⟩, List.not_mem_nil⟩)

def pV' : AllocView := { pV with heap := pV.heap.setRc 0x80 (incRefN 0 1) }

def prd' : ByteReader := writeBytes prd 0x80 (rcBytes (incRefN 0 1))

/-- **A cached persistent result's increment, its count word overlapped**
(`ThunkGetOwn.ownRunW`): `IncCountApart` holds (the count is only
read) where `CountApart`, the merged increment's premise, fails; the
call acquires the reference. -/
example (E : RuntimeEnv A) : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A [] (fun a => (fun _ => False) a ∧ a ≠ 0x40) (fun _ => False) (fun _ => 0))
        (OtherStep A [] (fun _ => False) (fun _ => 0)) c p ps u ∧
        u.g.V = pV' ∧ u.mine 0x80 = 1) ∧ ¬ ps.g.V.CountApart 0x80 := by
  have hget : ThunkGetAny mSpecs E 0x40 ps.g.V ps.g.rd (.ok (0x80, pV, prd)) :=
    ⟨tHdr, 24, 0x80, 0, rfl, by
      rw [iteF (show (0x80 : Nat) ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩
  have hinc : Inc 0x80 pV prd (.ok (pV', prd')) := by
    simp only [Inc, show ¬ IsScalar 0x80 by decide, ↓reduceIte]
    exact ⟨pO, rfl, rfl, fun x hx => writeBytes_writesOnly prd 0x80 _ x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩
  have hdom : ThunkGetOwnDomW A [] (fun a => (fun _ => False) a ∧ a ≠ 0x40) (fun _ => False)
      (fun _ => 0) mSpecs E ps 0x40 0x80 pV :=
    ⟨fun hdr size c ht => absurd ⟨hdr, size, c, ht⟩ ps_not_unforced, fun _ hq => hq.1.elim⟩
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkGetOwn.ownRunW (A := A) (Ψ := []) ps hget hinc hdom (GState.callIdle_nil rfl)
      (fun h => absurd h ps_not_unforced) (fun _ => ps_inv)
      (fun _ => ⟨List.not_mem_nil, ps_countWord, ps_incApart⟩) (fun _ => ps_reach)
      (fun h => absurd h ps_not_unforced) (fun h => absurd h ps_not_unforced)
  exact ⟨⟨c, p, u, hrun, hV, by rw [hm]; simp [ps, resultRefs]; decide⟩, ps_not_countApart⟩

/-- An active multi-threaded count just above `LEAN_RC_STICKY`: a drop
leaves it (`decRef`, the sticky arm), an increment writes it. -/
def aHdr : ObjHdr := ⟨Layout.rcSticky + 1, 8, 0, 0⟩

def aO : Obj := (aHdr, .ctor [] [])

def al : List (Nat × Obj) := [(0x40, gT), (0x80, aO)]

def aV : AllocView := ⟨.ofList al, [(0x80, 4)], [(0x40, 24)]⟩

def ard : ByteReader := readerOf al

/-- The threads' references to the object: its raw count, less the thunk's edge. -/
def aheld : Nat → Nat := heldOf [(0x40, 1), (0x80, (-(Layout.rcSticky + 1)).toNat - 1)]

def as : RunState := ⟨⟨aV, ard, aheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

/-- The state is of the invariant, its count accounted. -/
theorem as_inv : as.g.Inv :=
  show GlobalInv aV aheld [] [] from ⟨globalCount_of_check (l := al) (by decide), fun _ h => by cases h⟩

/-- Its count word is readable, and a drop's apartness asked of nothing (the drop leaves it). -/
theorem as_countWord : CountWordAt A as.g.V as.g.rd 0x80 :=
  ⟨aO, rfl, by decide, by unfold RcRange; decide, by decide, by decide, fun h => absurd (by decide) h⟩

/-- **`IncCountApart` is not vacuous**: the increment writes this count,
whose word the pending block overlaps. -/
theorem as_not_incApart : ¬ IncCountApart as.g.V 0x80 := fun h =>
  absurd ((h aO rfl (by decide)).2.1 (0x80, 4) List.mem_cons_self) (by decide)

/-! ## The selected return

`hF`'s code at `0x2000` has two legal returns (`bSpec`): the capture `K`
(`0x100`) itself, with no step, or a fresh constructor `B` (`0x300`) it
allocates, initializes and publishes, `K`'s reference moved into `B`'s
field (`CallStep.publish`, `K`'s count unchanged). `K` is protected
(`bQ`, beside the thunk) at count 1. The merged `ThunkGetOwnDom` asks
its increment clause of every return of the application, so it fails on
the return of `K` (`sel_old_fails`), and `ThunkGetOwn.ownRun` does not
apply to the return of `B` either. `ThunkGetOwnDomW` asks it of the
selected return: met at `B`, unprotected (`ThunkGetOwn.ownRunW`'s run,
the forcing then `B`'s increment), and refused at `K` (`sel_K_fails`),
whose forcing alone still runs (`ThunkForce.ownRunW`). The application's
domain is met by a direct `ILiftsAt` proof (`bLifts`): the allocating
branch's operations change the pending blocks, so no clause of
`LiftStepOK` applies to them (`stepOK_pending`); the sequential
`CodeLiftsAt` would ask `LiftEntry`, whose `protect` refuses a readable
protected `K` at count 1. -/

/-- With no root, nothing is reached. -/
theorem no_reach {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} (hr : ∀ r, ¬ roots r)
    {x : Nat} : ¬ OwnedReach H L P roots x := by
  intro h
  induction h with
  | root h => exact hr _ h
  | edge _ _ _ _ ih => exact ih

/-- The thunk and the capture protected. -/
def bQ : Nat → Prop := fun q => q = 0x40 ∨ q = 0x100

theorem bdisc : Discipline bQ hcaller hs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv hV hheld [] [] from
    ⟨globalCount_of_check (l := hl) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hcaller q ≤ hheld q; simp [hcaller, hheld]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hcaller q ≤ hheld q; simp [hcaller, hheld]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList hl
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl <;> simp only [show hs.g.V.heap 0x40 = some T from rfl,
      show hs.g.V.heap 0x100 = some hK from rfl, Option.some.injEq] at hx <;> subst hx <;>
      exact absurd hrc (by decide)
  owned a o ha ho h := by
    refine ⟨no_reach fun r hr => ?_, no_reach fun r hr => by cases hr⟩
    rcases hr with h' | ⟨⟨o', ho', h0⟩, -⟩
    · change 0 + hcaller r < hcaller r at h'; omega
    · have key : ∀ p ∈ hl, p.2.1.rc ≠ 0 := by decide
      exact key _ (mem_of_lookup ho') h0
  staleSource _ _ h := absurd h (by simp [hs])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [hs]) fun _ _ => by simp [hs]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne


/-- The fresh result: a constructor whose one field is `K`. -/
def bB : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

theorem bB_extent : bB.extent = 16 := by decide

theorem bB_refs : bB.2.refs = [0x100] := by decide

/-- The allocation of `B`'s block, its bytes written by the allocator. -/
def bVa (V : AllocView) : AllocView := { V with pending := (0x300, 16) :: V.pending }

def bRd (rd : ByteReader) : ByteReader := writeBytes rd 0x300 bB.encode

def bHeld (q : Nat) : Nat := argRefs [0x100, box 0] q - bB.2.refs.count q + if q = 0x300 then 1 else 0

def bS₁ (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨bVa V, bRd rd, argRefs [0x100, box 0], [(0x300, 16)], []⟩

def bS₂ (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨(bVa V).publish 0x300 bB, bRd rd, bHeld, [(0x300, 16)].erase (0x300, bB.extent), []⟩

/-- A code of two arguments, the capture and `lean_box(0)`, that returns
the capture with no step, or allocates `B` at `0x300` (where the view
has room) and returns it. -/
def bSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => args = [0x100, box 0] ∧
        ((obs = ⟨[], none⟩ ∧ r = 0x100 ∧ V' = V ∧ rd' = rd) ∨
          (V.Apart 0x300 16 ∧ r = 0x300 ∧ obs = (⟨[bS₁ V rd, bS₂ V rd], none⟩ : CallObs).toI ∧
            V' = (bVa V).publish 0x300 bB ∧ rd' = bRd rd))
    | .abort => False
  bound _ _ := 16

def bSpecs : CodeSpecs := fun fn => if fn = 0x2000 then some bSpec else none

theorem bArgs (q : Nat) : argRefs [0x100, box 0] q = single 0x100 q := by
  rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
  simp [argRefs]

theorem bHeld_eq : bHeld = resultRefs 0x300 := by
  funext q
  simp only [bHeld, bB_refs, bArgs, resultRefs, single]
  by_cases h1 : q = 0x100
  · subst h1; simp [IsScalar]
  · by_cases h2 : q = 0x300
    · subst h2; simp [IsScalar]
    · simp [h1, h2, List.count_singleton]

/-- The allocating branch's legal run. -/
theorem bRun (V : AllocView) (rd : ByteReader) (hap : V.Apart 0x300 16) :
    LegalRun (.anyRoom A) bSpec.globals (CallState.entry [0x100, box 0] V rd)
      [bS₁ V rd, bS₂ V rd] (bS₂ V rd) := by
  have hok : ObjAddrOK A 0x300 16 := by decide
  have hlen : bB.encode.length = 16 := by decide
  refine .step (.alloc (by unfold Packable; decide) (by decide) (by decide)
    ⟨by decide, by decide, hok, hap, rfl, by
      have := writeBytes_writesOnly rd 0x300 bB.encode; rw [hlen] at this; exact this⟩) <|
    .step (.publish (p := 0x300) (o := bB) (by rw [bB_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [bB_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl trivial
      (fun objs sc h x h1 h2 => by
        cases h; simp only [bB_extent, Layout.ctorObjsOff, List.length_cons, List.length_nil] at h1 h2
        omega)
      (by simp [bB]) (fun q => by
        show bB.2.refs.count q ≤ argRefs [0x100, box 0] q
        rw [bB_refs, bArgs]
        by_cases h : q = 0x100
        · subst h; simp [single]
        · simp [single, h, Ne.symm h])) <| .refl _

/-- `bSpec` is legal at every entry: no step and the capture's
reference returned, or `bRun`, within its bound. -/
theorem bLegal {args : List Nat} {V : AllocView} {rd : ByteReader} :
    bSpec.Legal (.anyRoom A) args V rd := by
  intro obs out hx
  match out, hx with
  | .ok (r, V', rd'), ⟨hargs, h⟩ =>
    subst hargs
    rcases h with ⟨hobs, hr, hV', hrd'⟩ | ⟨hap, hr, hobs, hV', hrd'⟩
    · subst hobs hr hV' hrd'
      rw [show (⟨[], none⟩ : ICallObs) = (⟨[], none⟩ : CallObs).toI from rfl]
      refine ⟨CallPost.sCallPost ⟨by decide, rfl, _, .refl _, rfl, rfl, funext OwnForce.hargs,
        rfl, rfl⟩, ?_⟩
      rw [CallObs.toI_demand]
      simp [CallObs.demand, CallObs.requests, CallState.grants, bSpec]
    · subst hr hobs hV' hrd'
      refine ⟨CallPost.sCallPost ⟨by decide, rfl, _, bRun V rd hap, rfl, rfl, bHeld_eq,
        by simp [bS₂, bB_extent], rfl⟩, ?_⟩
      rw [CallObs.toI_demand]
      simp [CallObs.demand, CallObs.requests, CallState.grants, CallState.grant, CallState.entry,
        bS₁, bS₂, align8, bSpec, bB_extent]

/-- An operation that changes the pending blocks is none `LiftStepOK`
asks of: an increment, a drop, an in-place write and a free keep them. -/
theorem stepOK_pending {Q : Nat → Prop} {hf : Nat → Nat} {G : Nat → Prop} {σ : RunState}
    {s t : CallState} (hp : t.view.pending ≠ s.view.pending) : LiftStepOK Q hf G σ s t := by
  refine ⟨fun a n _ hi _ => ?_, fun a _ hd _ => ?_, fun a o o' _ _ _ hV _ _ => ?_,
    fun a o _ _ _ hfr _ => ?_⟩
  · obtain ⟨o, -, hV, -⟩ := hi; exact absurd (congrArg AllocView.pending hV) hp
  · obtain ⟨o, -, hm⟩ := hd
    split at hm
    · split at hm
      · exact absurd (congrArg AllocView.pending hm.1) hp
      · obtain ⟨_, -, hV, -⟩ := hm; exact absurd (congrArg AllocView.pending hV) hp
    · obtain ⟨F, H', -, hV, -⟩ := hm; exact absurd (congrArg AllocView.pending hV) hp
  · exact absurd (congrArg AllocView.pending hV) hp
  · obtain ⟨_, _, -, -, hV, -⟩ := hfr; exact absurd (congrArg AllocView.pending hV) hp

theorem cons_ne {α : Type} (a : α) (l : List α) : a :: l ≠ l := fun h => by
  have := congrArg List.length h; simp at this

/-- **`bSpec`'s contract among other threads**, at any entry and for a
trivial continuation: the return of the capture is the empty lift; the
allocating branch's two operations (the allocation, the publication)
each change the pending blocks (`stepOK_pending`). -/
theorem bLifts {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {κ : RunState} {Vc : AllocView}
    {rdc : ByteReader} {P : Nat → RunState → Prop} (hP : ∀ g τ, P g τ) :
    ILiftsAt A Ψ Q₀ Q hf (.anyRoom A) κ bSpec ([0x100] ++ [box 0]) Vc rdc P := by
  intro _ _ _ hidle _ _ _ _ _
  refine ⟨CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) bLegal, fun io g V₂ rd₂ hex => ?_⟩
  obtain ⟨-, h⟩ := hex
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩
  · exact ⟨hidle, hP _ _⟩
  · refine ⟨hidle, stepOK_pending (cons_ne _ _), fun _ _ _ _ _ =>
      ⟨hidle, stepOK_pending ?_, fun _ _ _ _ _ => ⟨hidle, hP _ _⟩⟩⟩
    show ((bVa Vc).publish 0x300 bB).pending ≠ (bVa Vc).pending
    simp only [AllocView.publish, bVa, bB_extent, List.erase_cons_head]
    exact (cons_ne _ _).symm

/-- **The forcing's domain, met** (`ForceDomW`): the release frees the
closure, unprotected, and the code's contract is `bLifts`. -/
theorem bdomW : ForceDomW A [] bQ hcaller bSpecs (.anyRoom A) hs 0x40 := by
  intro hdr size c ht
  rw [show hs.g.V.heap 0x40 = some T from rfl] at ht
  cases ht
  refine ⟨by decide, fun rdc _ _ => ?_⟩
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [show (hs.thunkClaim 0x40 tHdr 24 0x80 rdc).g.V.heap 0x80 = some hF from
    (by decide : hV₁.heap 0x80 = some hF)] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun _ => ⟨StaleOnly.nil _, (show (0x80, hF.extent) ∈ hV₁.blocks by decide),
      fun h => absurd h (by unfold bQ; decide)⟩,
      fun h => absurd rfl h⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [bSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  exact bLifts fun _ _ => trivial

/-- After the release, the heap: the claimed thunk, `K` and the string. -/
theorem hVr_heap {a : Nat} {o : Obj} (h : hVr.heap a = some o) :
    (a = 0x40 ∧ o = (tHdr, .sealed .thunk 24 [0, 0])) ∨ (a = 0x100 ∧ o = hK) ∨ (a = 0x200 ∧ o = hS) := by
  by_cases h1 : a = 0x40
  · subst h1; rw [show hVr.heap 0x40 = some (tHdr, .sealed .thunk 24 [0, 0]) by decide] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  by_cases h2 : a = 0x100
  · subst h2; rw [show hVr.heap 0x100 = some hK by decide] at h; exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  by_cases h3 : a = 0x200
  · subst h3; rw [show hVr.heap 0x200 = some hS by decide] at h; exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  exfalso
  by_cases h4 : a = 0x80
  · subst h4; rw [show hVr.heap 0x80 = none by decide] at h; cases h
  have : hVr.heap a = none := by
    simp [hVr, hV₁, hV, AllocView.freeObj, AllocView.setThunk, LeanHeap.set,
      LeanHeap.erase, LeanHeap.ofList, hl, List.lookup, h1, h4]
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
  rw [this] at h; cases h

theorem hVr_apart : hVr.Apart 0x300 16 := by
  refine ⟨fun a o h => ?_, fun b hb => by simp [hVr, hV₁, hV, AllocView.freeObj, AllocView.setThunk] at hb,
    fun b hb => ?_⟩
  · rcases hVr_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have : b ∈ [(0x40, 24), (0x100, 8), (0x200, 40)] := by
      simpa [hVr, hV₁, hV, AllocView.freeObj, AllocView.setThunk] using hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> decide

/-- The application's two results. -/
def bV₂ : AllocView := (bVa hVr).publish 0x300 bB

theorem happK : Apply1 bSpecs (.anyRoom A) 0x80 (box 0) hV₁ hrd₁ (.ok (0x100, hVr, hrd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], by decide, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨bSpec, rfl, hVr, hrd₁, hhrel, trivial, ⟨[], none⟩, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩

theorem happB : Apply1 bSpecs (.anyRoom A) 0x80 (box 0) hV₁ hrd₁ (.ok (0x300, bV₂, bRd hrd₁)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], by decide, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨bSpec, rfl, hVr, hrd₁, hhrel, trivial, _, rfl, .inr ⟨hVr_apart, rfl, rfl, rfl, rfl⟩⟩

def bV' : AllocView := bV₂.setThunk 0x40 tHdr 24 0x300 0

def brd' : ByteReader := writeBytes (bRd hrd₁) 0x48 (leBytes 8 0x300)

theorem forceB : ThunkForce bSpecs (.anyRoom A) 0x40 hs.g.V hs.g.rd (.ok (0x300, bV', brd')) :=
  ⟨tHdr, 24, 0x80, rfl, by decide, hrd₁, hhw₁, hhz₁, bV₂, bRd hrd₁, tHdr, happB, by decide, rfl,
    fun x hx => writeBytes_writesOnly (bRd hrd₁) 0x48 (leBytes 8 0x300) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

theorem forceK : ThunkForce bSpecs (.anyRoom A) 0x40 hs.g.V hs.g.rd (.ok (0x100, hV', hrd')) :=
  ⟨tHdr, 24, 0x80, rfl, by decide, hrd₁, hhw₁, hhz₁, hVr, hrd₁, tHdr, happK, by decide, rfl,
    fun x hx => writeBytes_writesOnly hrd₁ 0x48 (leBytes 8 0x100) x (by simpa using hx),
    writeBytes_bytesAt _ _ _⟩

/-- **The merged domain fails**: the return of `K`, protected at count 1. -/
theorem sel_old_fails : ¬ ThunkGetOwnDom A [] bQ hcaller bSpecs (.anyRoom A) hs 0x40 := fun h =>
  absurd (((h tHdr 24 0 0x80 rfl).1 rfl).2 hrd₁ hhw₁ hhz₁ 0x100 hVr hrd₁ happK (.inr rfl) (by decide)
    hK (by decide)) (by decide)

/-- **The selected domain refuses the return of `K`**, the protected
object the increment would share. -/
theorem sel_K_fails :
    ¬ ThunkGetOwnDomW A [] (fun a => bQ a ∧ a ≠ 0x40) bQ hcaller bSpecs (.anyRoom A) hs 0x40 0x100 hV' :=
  fun h => absurd (h.2 (by decide) ⟨.inr rfl, by decide⟩ hK (by decide)) (by decide)

theorem btoks : hs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [hs, hV] at hb

/-- **The forcing to `K` runs** (`ThunkForce.ownRunW`): only the
increment's domain refuses it. -/
example : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => bQ a ∧ a ≠ 0x40) bQ hcaller) (OtherStep A [] bQ hcaller) c p hs u ∧
      u.g.V = hV' := by
  obtain ⟨c, p, u, hrun, hV, -⟩ :=
    ThunkForce.ownRunW hs forceK bdomW bdisc hwf.laid.laidOff btoks (GState.callIdle_nil rfl)
      (.inl rfl) (by decide)
  exact ⟨c, p, u, hrun, hV⟩

def bV'' : AllocView := { bV' with heap := bV'.heap.setRc 0x300 (incRefN 1 1) }

def brd'' : ByteReader := writeBytes brd' 0x300 (rcBytes (incRefN 1 1))

/-- **`lean_thunk_get_own` selecting the return of `B`**
(`ThunkGetOwn.ownRunW`): the forcing, then `B`'s increment, the call
holding its reference, where the merged `ThunkGetOwnDom` fails. -/
example : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStepM A [] (fun a => bQ a ∧ a ≠ 0x40) bQ hcaller) (OtherStep A [] bQ hcaller) c p hs u ∧
        u.g.V = bV'' ∧ u.mine 0x300 = 1) ∧
    ¬ ThunkGetOwnDom A [] bQ hcaller bSpecs (.anyRoom A) hs 0x40 := by
  have hget : ThunkGetAny bSpecs (.anyRoom A) 0x40 hs.g.V hs.g.rd (.ok (0x300, bV', brd')) :=
    ⟨tHdr, 24, 0, 0x80, rfl, by rw [iteT rfl]; exact forceB⟩
  have hinc : Inc 0x300 bV' brd' (.ok (bV'', brd'')) := by
    simp only [Inc, show ¬ IsScalar 0x300 by decide, ↓reduceIte]
    exact ⟨bB, by decide, rfl, fun x hx => writeBytes_writesOnly brd' 0x300 _ x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩
  have hdom : ThunkGetOwnDomW A [] (fun a => bQ a ∧ a ≠ 0x40) bQ hcaller bSpecs (.anyRoom A) hs 0x40
      0x300 bV' := ⟨bdomW, fun _ hq => absurd hq.1 (by unfold bQ; decide)⟩
  have hT : ∀ {hdr size v c}, hs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c]) → v = 0 :=
    fun ht => by rw [show hs.g.V.heap 0x40 = some T from rfl] at ht; cases ht; rfl
  obtain ⟨c, p, u, hrun, hV, -, hm, -⟩ :=
    ThunkGetOwn.ownRunW hs hget hinc hdom (GState.callIdle_nil rfl)
      (fun _ => ⟨bdisc, hwf.laid.laidOff, btoks⟩) (fun _ => bdisc.inv)
      (fun ⟨_, _, _, _, ht, hv, _⟩ => absurd (hT ht) hv) (fun ⟨_, _, _, _, ht, hv, _⟩ => absurd (hT ht) hv)
      (fun _ => .inl rfl) (fun _ => by decide)
  exact ⟨⟨c, p, u, hrun, hV, by rw [hm]; simp [hs, resultRefs]; decide⟩, sel_old_fails⟩

/-! ## A cached read with the thunk protected

The field and frame-lent forms ask `¬ Q t` only of an unforced thunk.
`cs` again, now with the thunk protected (`Qt`): the merged
`ThunkGetOwn.ownRunLent` asks `¬ Q t`, which fails; the cached lent run
exists, its increment's domain met (the result a scalar). -/

def Qt : Nat → Prop := fun q => q = 0x40

example (E : RuntimeEnv A) : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A [] Qt hf₀) (OtherStep A [] Qt hf₀) c p cs u ∧ u.g.V = csV) ∧ Qt 0x40 := by
  obtain ⟨c, p, u, hrun, hV, -⟩ :=
    ThunkGetOwn.ownRunLentW (A := A) (Ψ := []) cs (cs_get E) cs_inc (cs_dom E Qt Qt hf₀)
      (GState.callIdle_nil rfl) (fun h => absurd h cs_not_unforced) (fun _ => cs_inv)
      (fun h => absurd h cs_not_heap) (fun h => absurd h cs_not_heap)
      (fun h => absurd h cs_not_unforced) (fun h => absurd h cs_not_unforced)
      (fun h => absurd h cs_not_unforced)
  exact ⟨⟨c, p, u, hrun, hV⟩, rfl⟩

/-! ## The cached result is the parent

`ThunkGetOwn.ownRunFieldW`'s `hzr` is guarded by `r ≠ z ∨ IsScalar r`.
- **A scalar result at the parent's address.** The parent `Z₁` sits at
  address 1, `box 0`'s word: the invariant checks counts, not
  alignment, and an owning edge asks no aligned source. The thunk is
  cached at `box 0`, so the result is the parent's address but a
  scalar: `hreach` is asked only of a heap value, and `hzr` gives the
  parent's reach the run returns.
- **A heap result that is the parent** (`ThunkGetOwn.ownRunField_directW`).
  The thunk caches its own parent `P₂`: `hzr`'s guard is false, and
  the parent's reach is the result's, `hreach`. -/

/-- The parent at address 1, its one field the thunk. -/
def zP : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def zl : List (Nat × Obj) := [(1, zP), (0x40, csT)]

def zV : AllocView := ⟨.ofList zl, [], []⟩

def zrd : ByteReader := readerOf zl

/-- The caller's frame's reference, to the parent. -/
def zheld : Nat → Nat := heldOf [(1, 1)]

def zs : RunState := ⟨⟨zV, zrd, zheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

theorem zs_cached {hdr : ObjHdr} {size v c : Nat}
    (h : zs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c])) : v = box 0 := by
  rw [show zs.g.V.heap 0x40 = some csT from rfl] at h; cases h; rfl

theorem zs_not_unforced : ¬ ∃ hdr size c, zs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [0, c]) :=
  fun ⟨_, _, _, h⟩ => absurd (zs_cached h) (by decide)

theorem zs_not_heap : ¬ ∃ hdr size v c, zs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c]) ∧
    v ≠ 0 ∧ ¬ IsScalar v :=
  fun ⟨_, _, _, _, h, _, hs⟩ => hs (zs_cached h ▸ box_isScalar 0)

theorem zs_inv : zs.g.Inv :=
  show GlobalInv zV zheld [] [] from ⟨globalCount_of_check (l := zl) (by decide), fun _ h => by cases h⟩

/-- **The cached scalar result is the parent's address** (`box 0 = 1`):
`hzr` is asked (`IsScalar r`), and the run returns the parent's reach
and its edge. -/
example (E : RuntimeEnv A) : (∃ (c p : Nat → Nat) (u : RunState),
      GRun (OwnStep A [] fQ zheld) (OtherStep A [] fQ zheld) c p zs u ∧ u.g.V = zV ∧
        CallAccessible zheld u 1 ∧ u.g.OwnsEdge 1 0x40) ∧ box 0 = 1 := by
  have hget : ThunkGetAny mSpecs E 0x40 zs.g.V zs.g.rd (.ok (box 0, zV, zrd)) :=
    ⟨tHdr, 24, box 0, 0, rfl, by
      rw [iteF (show box 0 ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩
  have hdom : ThunkGetOwnDomW A [] fQ fQ zheld mSpecs E zs 0x40 (box 0) zV :=
    ⟨fun hdr size c ht => absurd ⟨hdr, size, c, ht⟩ zs_not_unforced, fun hs => absurd (box_isScalar 0) hs⟩
  obtain ⟨c, p, u, hrun, hV, -, -, -, -, -, -, -, -, hz, he⟩ :=
    ThunkGetOwn.ownRunFieldW (A := A) (Ψ := []) (z := 1) zs hget
      (show Inc (box 0) zV zrd (.ok (zV, zrd)) by simp [Inc, box_isScalar]) hdom
      (GState.callIdle_nil rfl) (fun h => absurd h zs_not_unforced) (fun _ => zs_inv)
      (fun h => absurd h zs_not_heap) (fun h => absurd h zs_not_heap)
      (fun h => absurd h zs_not_unforced)
      (fun _ _ => .root (.inl (by decide))) ⟨zP, rfl, by decide⟩
      (fun h => absurd h zs_not_unforced) (fun h => absurd h zs_not_unforced)
  exact ⟨⟨c, p, u, hrun, hV, hz, he⟩, by decide⟩

/-- The parent `P₂` at count 2: the caller's frame's reference and the
thunk's value. -/
def pP : Obj := (⟨2, 16, 1, 0⟩, .ctor [0x40] [])

/-- The thunk, its one reference `P₂`'s field, cached at `P₂`. -/
def pT : Obj := (tHdr, .sealed .thunk 24 [0x200, 0])

def ql : List (Nat × Obj) := [(0x40, pT), (0x200, pP)]

def qV : AllocView := ⟨.ofList ql, [], []⟩

def qrd : ByteReader := readerOf ql

def qheld : Nat → Nat := heldOf [(0x200, 1)]

def qs : RunState := ⟨⟨qV, qrd, qheld, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False,
  fun _ => False, none⟩

theorem qs_cached {hdr : ObjHdr} {size v c : Nat}
    (h : qs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [v, c])) : v = 0x200 := by
  rw [show qs.g.V.heap 0x40 = some pT from rfl] at h; cases h; rfl

theorem qs_not_unforced : ¬ ∃ hdr size c, qs.g.V.heap 0x40 = some (hdr, .sealed .thunk size [0, c]) :=
  fun ⟨_, _, _, h⟩ => absurd (qs_cached h) (by decide)

theorem qs_inv : qs.g.Inv :=
  show GlobalInv qV qheld [] [] from ⟨globalCount_of_check (l := ql) (by decide), fun _ h => by cases h⟩

theorem qs_countApart : qs.g.V.CountApart 0x200 := by
  refine ⟨fun d od h hne => ?_, fun q hq => ?_, fun b hb => ?_⟩
  · have key : ∀ p ∈ ql, p.1 ≠ 0x200 → 0x200 + 4 ≤ p.1 ∨ p.1 + p.2.extent ≤ 0x200 := by decide
    exact key _ (mem_of_lookup h) hne
  · simp [qs, qV] at hq
  · simp [qs, qV] at hb

theorem qs_countWord : CountWordAt A qs.g.V qs.g.rd 0x200 :=
  ⟨pP, rfl, by decide, by unfold RcRange; decide, by decide, by decide, fun _ => qs_countApart⟩

def qV' : AllocView := { qV with heap := qV.heap.setRc 0x200 (incRefN 2 1) }

def qrd' : ByteReader := writeBytes qrd 0x200 (rcBytes (incRefN 2 1))

/-- **The cached heap result is the parent** (`ThunkGetOwn.ownRunField_directW`):
`hzr`'s guard is false, the parent's reach the result's (`hreach`, the
caller's frame's reference); the run takes the parent's increment and
returns its reach and its edge. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] fQ qheld) (OtherStep A [] fQ qheld) c p qs u ∧ u.g.V = qV' ∧
      CallAccessible qheld u 0x200 ∧ u.g.OwnsEdge 0x200 0x40 := by
  have hget : ThunkGetAny mSpecs E 0x40 qs.g.V qs.g.rd (.ok (0x200, qV, qrd)) :=
    ⟨tHdr, 24, 0x200, 0, rfl, by
      rw [iteF (show (0x200 : Nat) ≠ 0 by decide)]; exact ⟨tHdr, 24, 0, rfl, by decide, rfl, rfl⟩⟩
  have hinc : Inc 0x200 qV qrd (.ok (qV', qrd')) := by
    simp only [Inc, show ¬ IsScalar 0x200 by decide, ↓reduceIte]
    exact ⟨pP, rfl, rfl, fun x hx => writeBytes_writesOnly qrd 0x200 _ x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩
  have hdom : ThunkGetOwnDomW A [] fQ fQ qheld mSpecs E qs 0x40 0x200 qV :=
    ⟨fun hdr size c ht => absurd ⟨hdr, size, c, ht⟩ qs_not_unforced, fun _ hq => hq.elim⟩
  have hreach : CallAccessible qheld qs 0x200 := .root (.inl (by decide))
  obtain ⟨c, p, u, hrun, hV, -, -, -, -, -, -, -, -, hz, he⟩ :=
    ThunkGetOwn.ownRunField_directW (A := A) (Ψ := []) (z := 0x200) qs hget hinc hdom
      (GState.callIdle_nil rfl) (fun h => absurd h qs_not_unforced) (fun _ => qs_inv)
      (fun _ => ⟨List.not_mem_nil, qs_countWord, fun _ _ _ => qs_countApart⟩) (fun _ => hreach)
      (fun h => absurd h qs_not_unforced) (fun h => absurd h qs_not_unforced)
      (fun _ h => absurd h (by decide)) ⟨pP, rfl, by decide⟩
      (fun h => absurd h qs_not_unforced) (fun h => absurd h qs_not_unforced)
  exact ⟨c, p, u, hrun, hV, hz, he⟩

/-! ## The shared forms' continuation

`ThunkGetOwn.ownRunFieldSharedW`, `ownRunFieldSharedIncW` and
`ownRunLentSharedIncW` ask of the application's continuation only that
the result's marking set avoid `Q`, the merged forms `ResultPrivate`.
At an arbitrary state neither implies the other. Below, an unshared,
unprotected result held by another thread has a marking set avoiding
an empty `Q` but is not private (`OtherAccessible`). Conversely, at
`gs₁` with `Q₁` the scalar `box 0` is private by `ResultPrivate`'s
scalar arm, while the count-1 object at its word, address 1, has the
marking set `[1]`, which meets `Q₁`. At the application's end, a state
of the discipline, idle, in which the call holds the result, disjointness
gives `ResultPrivate` (`ResultPrivate.of_threadLocal`), and that is the
only direction the forms use: they derive the rest there rather than
ask it. -/

def hl₁ : List (Nat × Obj) := [(0x100, hK)]

def ys : RunState := ⟨⟨⟨.ofList hl₁, [], []⟩, readerOf hl₁, heldOf [(0x100, 1)], [], [], [], [], [], [], []⟩,
  fun _ => 0, fun _ => False, fun _ => False, none⟩

example : (∀ M, MarkSet isUnshared ys.g.V.heap 0x100 M → ∀ x ∈ M, ¬ fQ x) ∧
    ¬ ResultPrivate fQ (fun _ => 0) 0x100 ys := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  rintro (h | ⟨o, ho, h⟩ | h)
  · exact absurd h (by decide)
  · rw [show ys.g.V.heap 0x100 = some hK from rfl] at ho; cases ho; exact absurd h (by decide)
  · exact (h _ (markSet_leaf (show ys.g.V.heap 0x100 = some hK from rfl) (by decide) rfl) 0x100
      (List.mem_singleton_self _)).2.1 (.root (.inl (by decide)))

/-! ## A raw-block initialization under `LiftStepOK` (LIFT-HP-RELAX)

`LiftStepOK`'s write clause matches, with `o' = o`, any step that keeps
the view and the held counts and changes bytes. A raw-block
initialization that writes (`CallStep.init`) is such a step. So while
the call holds a count-1 object, the clause asks `¬ Q` and `StaleOnly`
of that object, though the write is to the call's own raw block and
does not touch it.

In the fixture below, the call holds `hK` at the aligned address
`0x100`, at count 1, with the heap's own bytes (`readerOf`). It also
owns a raw block of 8 bytes at `0x200`, which is both raw and pending,
and it writes one byte of that block. With `0x100` protected (`(· = 0x100)`),
the step is a `CallStep.init` (`iS_init`) that `LiftStepOK` refuses
(`iS_liftStepOK_fails`).

The example is pointwise only. It shows `LiftStepOK` refusing the step,
but builds no lifted state meeting `CallStep.liftInitOp`'s premises.
That full witness is LIFT-HP-RELAX's named acceptance test: a `κ`, `K`,
`R` and `Rv` meeting every premise of `CallStep.liftInitOp` for the same
step (`κ.g.CallIdle`, the call's raw tokens in `R` and reserved ones in
`Rv`, `Laid`, `TokensOK`), at which `LiftStepOK` fails on that step. The clause is conservative, and LIFT-HP-RELAX closes this
gap. -/

def iV : AllocView := ⟨.ofList hl₁, [(0x200, 8)], []⟩

/-- The call holds `hK` (`0x100`, count 1) and the raw block `(0x200, 8)`, also pending. -/
def iS : CallState := ⟨iV, readerOf hl₁, heldOf [(0x100, 1)], [(0x200, 8)], []⟩

/-- One byte of the raw block written. -/
def iR : ByteReader := fun x => if x = 0x200 then some 0 else readerOf hl₁ x

def iT : CallState := ⟨iS.view, iR, iS.held, iS.raw, iS.resv⟩

theorem iS_raw_pending : ∀ b ∈ iS.raw, b ∈ iS.view.pending := by decide

theorem iS_init (E : RuntimeEnv A) (G : Nat → Prop) : CallStep E G iS iT :=
  .init (p := 0x200) (n := 8) (q := 0x200) (m := 1) (List.mem_singleton_self _) (Nat.le_refl _)
    (by decide) (fun x hx => by
      have : x ≠ 0x200 := by omega
      simp [iR, iS, this])

theorem iS_set : iV.heap.set 0x100 hK = iV.heap := funext fun c => by
  rw [LeanHeap.set_apply]
  split
  · subst ‹c = 0x100›; rfl
  · rfl

theorem iS_byte : readerOf hl₁ 0x200 = none := by decide

theorem iS_liftStepOK_fails (hf : Nat → Nat) (G : Nat → Prop) (σ : RunState) :
    ¬ LiftStepOK (· = 0x100) hf G σ iS iT := fun h =>
  (h.2.2.1 0x100 hK hK (by decide) rfl rfl
    (by show iV = { iV with heap := iV.heap.set 0x100 hK }; rw [iS_set])
    (funext fun q => (Nat.add_sub_cancel ..).symm)
    (.inr fun hb => by
      have := congrFun hb 0x200
      simp [iT, iS, iR, iS_byte] at this)).1 rfl

end LeanObjectModelTests.ForceWDomain
