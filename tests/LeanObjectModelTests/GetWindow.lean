/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.CallRules

/-!
# A ref's get window (`PendingOp.refGet`)

The caller's frame holds the multi-threaded ref `g` (`0x100`), whose slot
holds the multi-threaded box `0x40`. Another thread's `lean_st_ref_get`
on `g` has exchanged the slot with null and not yet stored the word back
(`w`: `g`'s slot null, the window `refGet 0x100 0x40 .open` in flight).
- In the heap the frame no longer reaches the box (`not_retained_w`), but
  reading the window's ref as holding its saved word (`GState.logHeap`) it
  does (`lretained_w`, `stable_w`): the path survives the window.
- No other thread's slot write of `g` is an `EnvStepP.write` while the
  window is open (`write_blocked`: the runtime's other ref primitives spin).
- The word the window saves is shared, derived from the shared closure
  before the opening (`s_word_shared`), so the opening, which asks
  nothing of it (`open_step`), leaves the window well formed (`w_pendWF`);
  and through the discipline: from a state of it with balanced holdings
  and encoded bytes (`discD`), the opening is another thread's step
  (`otherD`), and `OtherStep.discipline` derives the window's word shared
  from `sharedClosed` (`discD'`).
- A second window on `g` is not well formed (`two_windows`), and a
  window opened on a protected ref is not an `EnvStepP.pending`
  (`protected_excluded`: QREF).
- A persistent ref's window (PREF: `lean_st_ref_get` does not branch on
  persistence) is a `PendStep` (`persistent_open`), well formed
  (`persistent_ok`), another thread's step in the discipline (`otherP`,
  `discP'`), on a persistent ref a data load brings, an assumed step
  (`loadI`, a compacted region's objects, not a run of
  `initialize g ← IO.mkRef`: that allocates `g` at count 1 and marks it
  persistent, `lean_mark_persistent`; `openI`, the get after), and its whole get, opening, increment and close, is
  three `PendStep`s keeping the ref as retention reads it: saving a
  persistent box, whose increment leaves its count 0 (`openU`, `incU`,
  `closeU`), and saving a scalar (`openS`, `incS`, `closeS`). It changes the persistent ref physically, so
  `PendStep.persistent_back` asks that no window on it open or close
  (`persistent_back_needs_quiet`).
- A getter that reaches a persistent global directly, holding no
  reference to it, opens a window the ref lends itself
  (`Lender.WinOK`'s `Lender.persistent []`): its whole get (`openJ`,
  `incJ`, `closeJ`) from a state where no thread holds the ref, the
  records well formed, the opening another thread's step in the
  discipline (`otherJ`, `discJ'`). The changes this forces are witnessed:
  `PendingWF.step`'s persistence premise on a window's ref
  (`pendingWF_step_needs_persistent`) and `PendingOp.OK.lender_or`'s
  self-lent disjunct (`lender_or_needs_self`).
-/

namespace LeanObjectModelTests.GetWindow

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps

private abbrev A : AddrProfile := .aarch64_va48

def gHdr : ObjHdr := ⟨-2, 16, 0, Layout.tagRef⟩

/-- `g` holding the box. -/
def gb : Obj := (gHdr, .sealed .ref 16 [0x40])

/-- `g` with its slot taken by the window. -/
def g0 : Obj := (gHdr, .sealed .ref 16 [0])

def l : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gb)]

def hf : Nat → Nat := heldOf [(0x100, 1)]

/-- Before the get. -/
def s : GState :=
  ⟨⟨.ofList l, [], [(0x40, 16), (0x100, 16)]⟩, fun _ => none, heldOf [(0x40, 1), (0x100, 2)], [],
    [], [], [], [], [], []⟩

/-- The window open: `g`'s slot null, the box's reference parked by the window. -/
def w : GState :=
  { s with
    V := { s.V with heap := s.V.heap.set 0x100 g0 }
    held := heldOf [(0x40, 2), (0x100, 2)]
    pend := [.refGet 0x100 0x40 .open (.parked 0x100)] }

theorem w_g : w.V.heap 0x100 = some g0 := rfl

/-- The window's ref, as retention reads it, holds the saved word. -/
theorem w_log : w.logHeap 0x100 = some gb := rfl

theorem w_win : w.getWin 0x100 = some 0x40 := rfl

/-- A refill changes a null ref's slot alone. -/
example : ObjBody.refill 0x40 (.sealed .ref 16 [0x80]) = .sealed .ref 16 [0x80] := rfl
example : ObjBody.refill 0x40 (.sealed .thunk 24 [0, 0]) = .sealed .thunk 24 [0, 0] := rfl

/-- In the heap, the frame reaches `g` alone: its slot is null. -/
theorem retained_w {x : Nat} (h : Retained hf w x) : x = 0x100 := by
  induction h with
  | @root r hr =>
    by_cases e : r = 0x100
    · exact e
    · simp [hf, heldOf, List.lookup, beq_false_of_ne e] at hr
  | edge _ ho hlt _ ih =>
    subst ih; rw [w_g] at ho; cases ho
    simp [g0, ObjBody.refs] at hlt

theorem not_retained_w : ¬ Retained hf w 0x40 := fun h => by
  have := retained_w h; cases this

/-- **Reading the window's ref as holding its word, the frame retains the
box**: through `g`'s slot, as it will once the window closes. -/
theorem lretained_w : LRetained hf w 0x40 :=
  .edge (y := 0x100) (.root (by decide)) w_log (by decide) trivial

/-- The box is retained through a stable slot: `StableReach` reads the
window's ref with its word. -/
theorem stable_w : StableReach hf w 0x40 :=
  .edge (y := 0x100) (.root (by decide)) (LeanHeap.stable_eq_some w_log) (by decide) trivial

/-! ### `GState.keepQ_phys`'s converse fails while a window is open

The rule read in the heap alone admits an update the rule read in the
heap retention reads rejects. At `wO`, `w` with an outer ref `0x300`
holding `g` at count 1, held once: the update storing null into the
outer ref's slot meets every premise of `UpdateStep` stated over the
state before it (the object, its `UpdateAct`, the runtime's guard, `Q`,
the deletion list, the ledger, the consumed and receiver holdings), and
the rule read in the heap alone, protecting the box `0x40`
(multi-threaded): in the heap `g`'s slot is null, so the box is reached
from `g` by no stable edge. Retention reads the window, and reaches it, so
`UpdateKeepQ` rejects the update. The premises over the state after
it (the view, the holdings, the bytes) fix that state, and do not read
the rule. -/

def oHdr : ObjHdr := ⟨1, 16, 0, Layout.tagRef⟩

/-- An outer ref holding `g`, before and after an update emptying its slot. -/
def outer : Obj := (oHdr, .sealed .ref 16 [0x100])
def outer' : Obj := (oHdr, .sealed .ref 16 [0])

/-- `w` with the outer ref allocated and held once. -/
def wO : GState :=
  { w with
    V := { w.V with heap := w.V.heap.set 0x300 outer }
    held := heldOf [(0x40, 2), (0x100, 2), (0x300, 1)] }

/-- The update's consumed and produced references: it stores null and
releases `g`. -/
def cO : Nat → Nat := if outer.2.refWord 0 then single 0 else fun _ => 0
def pO : Nat → Nat := if outer.2.refWord 0x100 then single 0x100 else fun _ => 0

theorem cO_eq (q : Nat) : cO q = 0 := by simp [cO, outer, ObjBody.refWord]

/-- In the heap `wO` holds, nothing reaches the box from `g` by a stable
edge: `g` is null. -/
theorem wO_phys_reach {x : Nat}
    (h : OwnedReach wO.V.heap.stable wO.L (fun _ => True) (· = 0x100) x) : x = 0x100 := by
  induction h with
  | root hr => exact hr
  | @edge y z oy _ ho hlt _ ih =>
    subst ih
    simp only [LeanHeap.stable, Option.map_eq_some_iff] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    rw [show wO.V.heap 0x100 = some g0 from rfl] at ho₀; cases ho₀
    simp [g0, ObjBody.stable, ObjBody.refs] at hlt

/-- **The converse of `GState.keepQ_phys` fails**: the update `outer →
outer'` of `0x300` at `wO` meets `UpdateStep`'s premises over the state
before it and the rule read in the heap alone, protecting the box, and
fails the rule `UpdateKeepQ` states, read in the heap retention reads. -/
theorem keepQ_phys_converse_fails :
    wO.V.heap 0x300 = some outer ∧ UpdateAct outer outer' cO pO ∧ outer.UpdateGuard ∧
    ¬ (· = 0x40) 0x300 ∧ 0x300 ∉ wO.D ∧ (∀ z, wO.L.count (.stale 0x300 z) = 0) ∧
    (∀ q, cO q ≤ wO.held q) ∧ cO 0x300 < wO.held 0x300 ∧
    (∀ u, 0 < outer.2.stable.refs.count u → outer'.2.stable.refs.count u = 0 →
      ∀ a oa, (· = 0x40) a → wO.V.heap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach wO.V.heap.stable wO.L (fun _ => True) (· = u) a) ∧
    ¬ (∀ u, 0 < outer.2.stable.refs.count u → outer'.2.stable.refs.count u = 0 →
      ∀ a oa, (· = 0x40) a → wO.V.heap a = some oa → oa.1.rc < 0 →
      ¬ OwnedReach wO.logHeap.stable wO.L (fun _ => True) (· = u) a) := by
  refine ⟨rfl, .store .ref, (show (0 : Int) < 1 by decide), by decide, List.not_mem_nil, fun _ => rfl,
    fun q => by rw [cO_eq]; exact Nat.zero_le _, by rw [cO_eq]; decide,
    fun u hu hu' a _ hq _ _ hr => ?_, fun h => ?_⟩
  · subst hq
    have hu0 : u = 0x100 := by
      by_cases e : u = 0x100
      · exact e
      · simp [outer, ObjBody.stable, ObjBody.refs] at hu; exact hu.1
    subst hu0
    have e := wO_phys_reach hr
    cases e
  · exact h 0x100 (by decide) (by decide) 0x40 (box (-1)) rfl rfl (by decide)
      (.edge (y := 0x100) (.root rfl) (LeanHeap.stable_eq_some (show wO.logHeap 0x100 = some gb from rfl))
        (by decide) trivial)

/-- **No slot write of `g` while the window is open**: `EnvStepP.write`'s
last premise fails for it. -/
theorem write_blocked :
    ¬ ((∃ size v, g0.2 = .sealed .ref size v) → ∀ op ∈ w.pend, op.getWord? 0x100 = none) :=
  fun h => by
    have := h ⟨16, [0], rfl⟩ _ (List.mem_singleton_self _)
    simp [PendingOp.getWord?] at this

/-- Two windows on `g`. -/
def w2 : GState := { w with pend := [.refGet 0x100 0x40 .open (.parked 0x100), .refGet 0x100 0x40 .incd (.parked 0x100)] }

theorem two_windows : ¬ (PendingOp.refGet 0x100 0x40 .open (.parked 0x100)).OK w2 := fun h => by
  have h1 := h.2.2.2.1
  have : w2.winCount 0x100 = 2 := rfl
  omega

/-- **QREF**: with `g` protected, the window's opening, from `s` to `w`,
fails `EnvStepP.pending`'s premise on the windows a step changes. -/
theorem protected_excluded :
    ¬ ∀ x v b l, w.pend.count (.refGet x v b l) ≠ s.pend.count (.refGet x v b l) → ¬ (x = 0x100) :=
  fun h => h 0x100 0x40 .open (.parked 0x100) (by decide) rfl

/-- **A ref with an open window cannot be protected**: no discipline
protects `g` at `w` (`Discipline.winNotQ`), whatever the caller's frame
holds, so `Discipline.protect` asks that no window be open on the object it
protects. -/
theorem protect_forced {Q : Nat → Prop} {hf' : Nat → Nat} {mine : Nat → Nat} {res mk : Nat × Nat → Prop} :
    ¬ Discipline (fun a => Q a ∨ a = 0x100) hf' ⟨w, mine, res, mk, none⟩ :=
  fun hd => hd.winNotQ 0x100 0x40 .open (.parked 0x100) (List.mem_singleton_self _) (.inr rfl)

/-! ## The saved word shared, from the shared closure -/

/-- Before the get the state is shared-closed: `g` and the box are shared,
`g`'s one reference the box. -/
theorem s_closed : s.SharedClosed := GState.sharedClosed_of_ofList l

/-- **The word a window on `g` would save is shared**, derived from the
shared closure (`GState.SharedClosed.ref_word`): `g` is shared, off the
deletion list, unmarked, with no `stale` entry, so its slot is an owning
edge, to a shared object. -/
theorem s_word_shared : ∃ ow, s.V.heap 0x40 = some ow ∧ isUnshared ow.1.rc = false :=
  s_closed.ref_word (x := 0x100) (h := gHdr) (size := 16) rfl (by decide) List.not_mem_nil
    (by rintro ⟨r, hr, -⟩; cases hr) rfl (by decide) (by decide)

/-- **The opening, from `s` to `w`, is a `PendStep`** (`getOpen`), which no
longer asks that the saved word be shared. -/
theorem open_step :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) s w := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [w, s, heldOf, List.lookup, e, beq_false_of_ne e]

/-- **The window's record is well formed at `w`**, its saved word shared
(`PendingOp.OK`'s clause), carried by `PendStep.pendWF` from the opening,
whose premise on the word the shared closure before it discharges
(`s_word_shared`), as `OtherStep.discipline` does from the discipline's
`sharedClosed`. -/
theorem w_pendWF : w.PendingWF :=
  open_step.pendWF (GState.PendingWF.nil rfl fun _ => rfl) fun x v l' h _ => by
    simp only [w, s, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact s_word_shared

/-- The window's word at `w` is shared (`GState.PendingWF.winWord_shared`). -/
example : ∃ ow, w.V.heap 0x40 = some ow ∧ isUnshared ow.1.rc = false :=
  w_pendWF.winWord_shared w_win (by decide)

/-! ## Codex round 1's reproducers -/

/-- A pair whose field is the only reference to `g`. -/
def pr : Obj := (⟨-1, 16, 0, 0⟩, .ctor [0x100] [])

/-- **A borrowed receiver**, before the get: the caller's frame holds `g`,
the getter only the pair whose field is `g` (`p.1.get` of a borrowed `p`:
`lean_ctor_get` then `lean_st_ref_get`), and the slot's the only
reference to the box. -/
def sB : GState :=
  { s with
    V := { s.V with heap := s.V.heap.set 0x200 pr }
    held := heldOf [(0x100, 1), (0x200, 1)] }

/-- The window open, its lender the pair's owning field. -/
def wB : GState :=
  { sB with
    V := { sB.V with heap := sB.V.heap.set 0x100 g0 }
    held := heldOf [(0x40, 1), (0x100, 1), (0x200, 1)]
    pend := [.refGet 0x100 0x40 .open (.slot [0x200])] }

/-- The opening, from the borrowed receiver, is a `PendStep` (`getOpen`):
the getter parks the pair (`Lender.parkedAt`), not `g`, and the box's
reference the exchange hands it. -/
theorem borrowed_open :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sB wB := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gHdr) (size := 16) (l := .slot [0x200])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inl ⟨by simp, by simp [sB, s], fun k y x h1 h2 => ?_, 0x200, rfl, pr, rfl, by decide⟩,
      fun y hy => ?_, by decide, fun y hy => ?_⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  · cases k with
    | zero => simp at h2
    | succ k => simp at h1
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show sB.V.heap 0x200 = some pr from rfl] at ho; cases ho; cases hb
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size w ho hb
    rw [show sB.V.heap 0x200 = some pr from rfl] at ho; cases ho; cases hb
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [wB, sB, heldOf, List.lookup, e, beq_false_of_ne e]

/-- The getter's parked references are the pair's and the box's: `g`'s
count is the frame's and the pair's field's alone. -/
example : wB.pendHeld 0x200 = 1 ∧ wB.pendHeld 0x40 = 1 ∧ wB.pendHeld 0x100 = 0 := by decide

theorem borrowed_ok : (PendingOp.refGet 0x100 0x40 .open (.slot [0x200])).OK wB := by
  refine ⟨by decide, List.not_mem_nil, ⟨gHdr, 16, rfl, by decide⟩, by decide,
    fun _ => ⟨box (-1), rfl, by decide⟩,
    .inl ⟨by simp, by simp [wB, sB, s], fun k y x h1 h2 => ?_, 0x200, rfl, pr, rfl, by decide⟩,
    fun y hy => ?_, by decide, (fun h => nomatch h), fun y hy => ?_⟩
  · cases k with
    | zero => simp at h2
    | succ k => simp at h1
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show wB.V.heap 0x200 = some pr from rfl] at ho; cases ho; cases hb
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size w ho hb
    rw [show wB.V.heap 0x200 = some pr from rfl] at ho; cases ho; cases hb

/-- **The opening's new park is credited**: with the slot's the only
reference to the box (`held 0x40 = 0` before the get, `1` after), the
window's parked reference to the box exceeds what the threads held before
the step, and is what the step produced (`p 0x40 = 1`), credited by
`OtherStep.notPending`'s `min (p q) (winHeld' q - winHeld q)`. -/
def sC : GState := { s with held := heldOf [(0x100, 2)] }

def wC : GState := { w with held := heldOf [(0x40, 1), (0x100, 2)] }

example : ¬ (wC.pendHeld 0x40 ≤ sC.held 0x40) := by decide

example : wC.pendHeld 0x40 ≤ sC.held 0x40 + min 1 (wC.winHeld 0x40 - sC.winHeld 0x40) := by decide

/-! ## A persistent ref's window (PREF) -/

/-- `g` persistent (count 0: `lean_mark_persistent`, a module
initializer's global). `lean_st_ref_get` does not branch on persistence:
`ref_maybe_mt` sends a persistent ref down the atomic path, whose window
is the same exchange with null and back. -/
def gPHdr : ObjHdr := ⟨0, 16, 0, Layout.tagRef⟩

/-- Before the get on the persistent `g`. -/
def sP : GState := { s with V := { s.V with heap := s.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0x40]) } }

/-- The window open on the persistent `g`: its slot null, its count 0. -/
def wP : GState :=
  { sP with
    V := { sP.V with heap := sP.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0]) }
    held := heldOf [(0x40, 2), (0x100, 2)]
    pend := [.refGet 0x100 0x40 .open (.parked 0x100)] }

/-- **The opening of a persistent ref's window is a `PendStep`**
(`getOpen`, which asks the ref's count shared, not nonzero). -/
theorem persistent_open :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sP wP := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wP, sP, s, heldOf, List.lookup, e, beq_false_of_ne e]

/-- The window's record is well formed at `wP`, carried by
`PendStep.pendWF` from the opening. -/
theorem wP_pendWF : wP.PendingWF :=
  persistent_open.pendWF (GState.PendingWF.nil rfl fun _ => rfl) fun x v l' h _ => by
    simp only [wP, sP, s, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact ⟨box (-1), rfl, by decide⟩

/-- **A persistent ref's window is well formed** (`PendingOp.OK`): its ref
is shared at count 0. -/
theorem persistent_ok : (PendingOp.refGet 0x100 0x40 .open (.parked 0x100)).OK wP :=
  wP_pendWF.lender _ (List.mem_singleton_self _)

/-- The window's ref, as retention reads it, holds the saved word. -/
theorem wP_log : wP.logHeap 0x100 = some (gPHdr, .sealed .ref 16 [0x40]) := rfl

/-- **`PendStep.persistent_back`'s premise is needed** (a forced
weakening, PREF): the opening of a persistent ref's window changes the
persistent ref, `[0x40] → [0]`, at count 0 throughout. -/
theorem persistent_back_needs_quiet :
    ∃ (c p : Nat → Nat) (s₀ s₁ : GState) (r : Nat) (o' : Obj),
      PendStep A c p s₀ s₁ ∧ s₁.V.heap r = some o' ∧ o'.1.rc = 0 ∧ s₀.V.heap r ≠ some o' :=
  ⟨_, _, sP, wP, 0x100, _, persistent_open, rfl, rfl, by simp [sP, LeanHeap.set]⟩

/-- What the opening keeps of the persistent ref: its header
(`PendStep.persistent_header_back`), and its body as retention reads it
(`PendStep.persistent_log_back`: the window refills the slot). -/
example : sP.logHeap 0x100 = some (gPHdr, .sealed .ref 16 [0x40]) :=
  persistent_open.persistent_log_back (GState.PendingWF.nil rfl fun _ => rfl) wP_log rfl

/-! ## The opening as another thread's step, in the discipline -/

/-- `g`'s encoding once its slot is taken. -/
def lW : List (Nat × Obj) := [(0x40, box (-1)), (0x100, g0)]

/-- `sC` (the frame's reference to `g` and another thread's, the slot's
to the box) with its bytes encoding the heap. -/
def sD : GState := { sC with rd := readerOf l }

/-- `wC`, the window open, its bytes encoding `g`'s null slot. -/
def wD : GState := { wC with rd := readerOf lW }

def σD : RunState := ⟨sD, fun _ => 0, fun _ => False, fun _ => False, none⟩

def τD : RunState := ⟨wD, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem hf_eq (q : Nat) : hf q = if q = 0x100 then 1 else 0 := by
  by_cases e : q = 0x100
  · subst e; decide
  · simp [hf, heldOf, List.lookup, beq_false_of_ne e, e]

theorem heldD_eq (q : Nat) : sD.held q = if q = 0x100 then 2 else 0 := by
  by_cases e : q = 0x100
  · subst e; decide
  · simp [sD, sC, heldOf, List.lookup, beq_false_of_ne e, e]

theorem pendHeldD_eq (q : Nat) :
    wD.pendHeld q = (if q = 0x100 then 1 else 0) + if q = 0x40 then 1 else 0 := by
  by_cases e₁ : q = 0x100
  · subst e₁; decide
  · by_cases e₂ : q = 0x40
    · subst e₂; decide
    · simp [wD, wC, w, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e₁, e₂]

theorem winHeldD_eq (q : Nat) : wD.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wD, wC, w, GState.winHeld, PendingOp.winParked, e]

/-- The opening writes only `g`'s storage. -/
theorem writesD : WritesOnly sD.rd wD.rd 0x100 (Obj.extent gb) := by
  intro x hx
  have hb : (box (-1)).encode.length = 16 := by decide
  have h1 : gb.encode.length = 16 := by decide
  have h2 : g0.encode.length = 16 := by decide
  have he : gb.extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 16) := by omega
  simp only [sD, wD, readerOf, l, lW, List.find?_cons, hb, h1, h2, hn, decide_false]

theorem offD {x : Nat} (e : x ≠ 0x100) : wD.V.heap x = sD.V.heap x := by
  simp [wD, wC, w, sD, sC, LeanHeap.set, e]

/-- The opening changes `g` alone. -/
theorem changedD {x : Nat} (hx : sD.Changed wD x) : x = 0x100 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (offD e)) fun hb =>
    hb.eq_of_writes writesD fun z o hz e => by
      have hm := mem_of_lookup (l := l) hz
      simp only [l, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

/-- The opening of `g`'s window from `sD`, with encoded bytes. -/
theorem openD :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sD wD := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesD (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wD, wC, w, sD, sC, heldOf, List.lookup, e, beq_false_of_ne e]

/-- Before the get, a state of the discipline protecting nothing: the
call holds nothing, the caller's frame one reference to `g`. -/
theorem discD : Discipline (fun _ => False) hf σD where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l) (hl := [(0x100, 2)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σD, sD, sC, s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σD, sD, sC, s]) fun _ _ => by simp [σD, sD, sC, s]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The opening is another thread's step** (`OtherStep`, its
`EnvStepP.pending`): it changes `g` alone, which another thread holds, and
produces the box's reference the window parks (`notPending`'s credit). -/
theorem otherD : OtherStep A [] (fun _ => False) hf (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σD τD := by
  refine ⟨.pending openD (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σD, sD, sC, s, GState.writers]), rfl, .inr (.inl openD),
    fun _ h => absurd h (by simp [σD, sD, sC, s]),
    fun op hl => by
      cases op with
      | refGet x y b l =>
        cases l <;> simp [PendingOp.callLent] at hl
        simp [σD, τD, sD, wD, wC, sC, s, w]
      | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hf q ≤ sD.held q
    rw [hf_eq, heldD_eq]; split <;> omega
  · rw [GState.markHeld_nil rfl]
    show 0 + 0 + hf q + 0 + wD.pendHeld q + sD.L.count (.incPending q) ≤
      sD.held q + min (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (wD.winHeld q - sD.winHeld q)
    rw [hf_eq, heldD_eq, pendHeldD_eq, winHeldD_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [sD, sC, s, e₁, e₂]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changedD hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inl (by decide))))
    · exact .inr (.inl (.edge (y := 0x100) (.root (.inl (by decide))) rfl (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g0, ObjBody.refs] at hy
    · rw [show τD.g.V.heap x = σD.g.V.heap x from offD e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changedD hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g0, ObjBody.refs] at hlt
    · rw [show τD.g.V.heap x = σD.g.V.heap x from offD e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- **The discipline after the opening, through `OtherStep.discipline`**:
the path that derives the window's saved word shared from the
discipline's `sharedClosed` before the opening (the opening's
`PendStep.pendWF` premise), here with balanced holdings and encoded
bytes. The window's word is shared at `τD`. -/
theorem discD' : Discipline (fun _ => False) hf τD := (otherD.discipline discD).2.1

example : ∃ ow, τD.g.V.heap 0x40 = some ow ∧ isUnshared ow.1.rc = false :=
  discD'.pendWF.winWord_shared (show τD.g.getWin 0x100 = some 0x40 from rfl) (by decide)

/-! ## A persistent ref's window as another thread's step, in the discipline (PREF)

The same opening on a persistent `g` (count 0, as `lean_mark_persistent`
leaves a module initializer's global ref): from a state of the
discipline it is another thread's step (`otherP`), and
`OtherStep.discipline` carries the discipline across it (`discP'`): the
persistent ref stays a root every thread reaches, its slot's word parked
by the window, and retention reads the ref as holding its word. -/

/-- The persistent `g` holding the box. -/
def gbP : Obj := (gPHdr, .sealed .ref 16 [0x40])

/-- The persistent `g` with its slot taken by the window. -/
def g0P : Obj := (gPHdr, .sealed .ref 16 [0])

def lP : List (Nat × Obj) := [(0x40, box (-1)), (0x100, gbP)]

def lWP : List (Nat × Obj) := [(0x40, box (-1)), (0x100, g0P)]

/-- Before the get: the frame's reference to `g` and the slot's to the box. -/
def sDP : GState :=
  ⟨⟨.ofList lP, [], [(0x40, 16), (0x100, 16)]⟩, readerOf lP, heldOf [(0x100, 2)], [],
    [], [], [], [], [], []⟩

/-- The window open: `g`'s slot null, the box's reference parked. -/
def wDP : GState :=
  { sDP with
    V := { sDP.V with heap := sDP.V.heap.set 0x100 g0P }
    rd := readerOf lWP
    held := heldOf [(0x40, 1), (0x100, 2)]
    pend := [.refGet 0x100 0x40 .open (.parked 0x100)] }

def σP : RunState := ⟨sDP, fun _ => 0, fun _ => False, fun _ => False, none⟩

def τP : RunState := ⟨wDP, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem heldP_eq (q : Nat) : sDP.held q = if q = 0x100 then 2 else 0 := by
  by_cases e : q = 0x100
  · subst e; decide
  · simp [sDP, heldOf, List.lookup, beq_false_of_ne e, e]

theorem pendHeldP_eq (q : Nat) :
    wDP.pendHeld q = (if q = 0x100 then 1 else 0) + if q = 0x40 then 1 else 0 := by
  by_cases e₁ : q = 0x100
  · subst e₁; decide
  · by_cases e₂ : q = 0x40
    · subst e₂; decide
    · simp [wDP, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e₁, e₂]

theorem winHeldP_eq (q : Nat) : wDP.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wDP, GState.winHeld, PendingOp.winParked, e]

/-- The opening writes only `g`'s storage. -/
theorem writesP : WritesOnly sDP.rd wDP.rd 0x100 (Obj.extent gbP) := by
  intro x hx
  have hb : (box (-1)).encode.length = 16 := by decide
  have h1 : gbP.encode.length = 16 := by decide
  have h2 : g0P.encode.length = 16 := by decide
  have he : gbP.extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 16) := by omega
  simp only [sDP, wDP, readerOf, lP, lWP, List.find?_cons, hb, h1, h2, hn, decide_false]

theorem offP {x : Nat} (e : x ≠ 0x100) : wDP.V.heap x = sDP.V.heap x := by
  simp [wDP, LeanHeap.set, e]

/-- The opening changes `g` alone. -/
theorem changedP {x : Nat} (hx : sDP.Changed wDP x) : x = 0x100 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (offP e)) fun hb =>
    hb.eq_of_writes writesP fun z o hz e => by
      have hm := mem_of_lookup (l := lP) hz
      simp only [lP, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

/-- **The opening of the persistent `g`'s window from `sDP`**, with
encoded bytes: a `PendStep`, its ref at count 0. -/
theorem openP :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sDP wDP := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesP (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wDP, sDP, heldOf, List.lookup, e, beq_false_of_ne e]

/-- Before the get, a state of the discipline protecting nothing: the
call holds nothing, the caller's frame one reference to the persistent
`g`. -/
theorem discP : Discipline (fun _ => False) hf σP where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lP) (hl := [(0x100, 2)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hf q ≤ sDP.held q
    rw [hf_eq, heldP_eq]; split <;> omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hf q ≤ sDP.held q
    rw [hf_eq, heldP_eq]; split <;> omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lP
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σP, sDP])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σP, sDP]) fun _ _ => by simp [σP, sDP]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The opening on the persistent `g` is another thread's step**
(`OtherStep`, its `EnvStepP.pending`): it changes `g` alone, which another
thread holds, and produces the box's reference the window parks. -/
theorem otherP : OtherStep A [] (fun _ => False) hf (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σP τP := by
  refine ⟨.pending openP (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σP, sDP, GState.writers]), rfl, .inr (.inl openP),
    fun _ h => absurd h (by simp [σP, sDP]),
    fun op hl => by
      cases op with
      | refGet x y b l =>
        cases l <;> simp [PendingOp.callLent] at hl
        simp [σP, τP, sDP, wDP]
      | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hf q ≤ sDP.held q
    rw [hf_eq, heldP_eq]; split <;> omega
  · rw [GState.markHeld_nil rfl]
    show 0 + 0 + hf q + 0 + wDP.pendHeld q + sDP.L.count (.incPending q) ≤
      sDP.held q + min (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (wDP.winHeld q - sDP.winHeld q)
    rw [hf_eq, heldP_eq, pendHeldP_eq, winHeldP_eq]
    by_cases e₁ : q = 0x100
    · subst e₁; decide
    · by_cases e₂ : q = 0x40
      · subst e₂; decide
      · simp [sDP, e₁, e₂]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changedP hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inl (by decide))))
    · exact .inr (.inl (.edge (y := 0x100) (.root (.inl (by decide))) rfl (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g0P, ObjBody.refs] at hy
    · rw [show τP.g.V.heap x = σP.g.V.heap x from offP e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changedP hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g0P, ObjBody.refs] at hlt
    · rw [show τP.g.V.heap x = σP.g.V.heap x from offP e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- **The discipline after the persistent ref's opening**, through
`OtherStep.discipline`; the window's word is shared at `τP`, and the
persistent ref, as retention reads it, still holds it. -/
theorem discP' : Discipline (fun _ => False) hf τP := (otherP.discipline discP).2.1

example : ∃ ow, τP.g.V.heap 0x40 = some ow ∧ isUnshared ow.1.rc = false :=
  discP'.pendWF.winWord_shared (show τP.g.getWin 0x100 = some 0x40 from rfl) (by decide)

example : τP.g.logHeap 0x100 = some gbP := rfl

/-! ## A loaded persistent ref, read (PREF)

A data load (`lean_compacted_region_read`, a module's compacted objects)
makes objects persistent from the start, at count 0, with no allocation
record: an assumed step (`EnvStepP.assumed`'s fresh clause: count 0,
references only to shared objects). Here the load brings the ref `g`
(`0x100`) holding the persistent box `u` (`0x40`), and gives a thread a
reference to `g` (`loadI`); a get on `g` then opens its window, saving
the persistent `u` (`openI`, well formed: `wI_pendWF`). This is a load,
not a run of a module initializer such as `initialize g ← IO.mkRef v`:
that allocates `g` (`lean_st_mk_ref`, count 1, an allocation record) and
then marks it persistent (`lean_mark_persistent`, an `EnvMark` step that
keeps the record); `openI` tests the get on the persistent ref either
leaves, from the load's state. -/

/-- The loaded heap: the persistent box `u` and the persistent ref `g`
holding it. -/
def lI : List (Nat × Obj) := [(0x40, RelySteps.box 0), (0x100, gbI)]
where gbI : Obj := (gPHdr, .sealed .ref 16 [0x40])

/-- Before the load: no object, the reader already encoding the module's
data. -/
def s₀ : GState :=
  ⟨⟨.ofList [], [], []⟩, readerOf lI, fun _ => 0, [], [], [], [], [], [], []⟩

/-- After the load: the module's objects, persistent, and the reading
thread's reference to `g`. -/
def sI : GState :=
  ⟨⟨.ofList lI, [], []⟩, readerOf lI, heldOf [(0x100, 1)], [], [], [], [], [], [], []⟩

theorem lI_ok : HeapListOK A lI := by decide

theorem sI_wf : sI.V.WF A (readerOf lI) :=
  ⟨encodes_readerOf (by decide) lI_ok, List.nodup_nil, (fun _ h => by simp [sI] at h), by decide,
    fun _ h => by simp [sI] at h, lI_ok.readerOf_within⟩

theorem sI_heap {x : Nat} {o' : Obj} (h : sI.V.heap x = some o') :
    (x = 0x40 ∧ o' = RelySteps.box 0) ∨ (x = 0x100 ∧ o' = lI.gbI) := by
  simp only [sI, lI, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

/-- **The module's load is an assumed step**: its fresh objects are
persistent, and `g`'s one reference is to the persistent `u`. -/
theorem loadI : EnvStep A [] (fun _ => False) hf (fun _ => 0) (heldOf [(0x100, 1)]) s₀ sI := by
  refine .assumed (own := fun _ => 0) (fun _ => Nat.zero_le _) (fun _ _ => .inl rfl) ?_
    (fun _ => Nat.zero_le _) (fun _ => ⟨globalCount_of_check (l := lI) (hl := [(0x100, 1)]) (by decide),
      fun _ h => by cases h⟩) rfl rfl rfl
    (fun x o' _ _ => ⟨fun a o ha => by simp [s₀, LeanHeap.ofList] at ha, fun b hb => by simp [s₀] at hb,
      fun b hb => by simp [s₀] at hb⟩)
    (fun _ _ h => by cases h) rfl rfl (fun _ _ _ h => by cases h)
    (fun x o' _ ho' => ?_) (fun _ _ _ => sI_wf.laid.laidOff) (fun _ h => by simp [s₀] at h) rfl rfl rfl rfl
  · funext q; show heldOf [(0x100, 1)] q = 0 + heldOf [(0x100, 1)] q - 0; omega
  · rcases sI_heap ho' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, fun z hz => by simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hz⟩
    · refine ⟨rfl, fun z hz => ?_⟩
      obtain rfl : z = 0x40 := by
        simp [lI.gbI, ObjBody.refs] at hz; omega
      exact ⟨RelySteps.box 0, rfl, by decide, List.not_mem_nil, GState.not_marked_nil rfl _⟩

/-- `g` with its slot taken, encoded. -/
def lWI : List (Nat × Obj) := [(0x40, RelySteps.box 0), (0x100, (gPHdr, .sealed .ref 16 [0]))]

/-- The window open on the loaded `g`, its slot null and its bytes so
encoded, `u`'s reference the getter's, parked. -/
def wI : GState :=
  { sI with
    V := { sI.V with heap := sI.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0]) }
    rd := readerOf lWI
    held := heldOf [(0x40, 1), (0x100, 1)]
    pend := [.refGet 0x100 0x40 .open (.parked 0x100)] }

/-- The opening writes only `g`'s storage. -/
theorem writesI : WritesOnly sI.rd wI.rd 0x100 (Obj.extent lI.gbI) := by
  intro x hx
  have hb : (RelySteps.box 0).encode.length = 16 := by decide
  have h1 : lI.gbI.encode.length = 16 := by decide
  have h2 : Obj.encode (gPHdr, ObjBody.sealed .ref 16 [0]) = g0P.encode := rfl
  have h2' : g0P.encode.length = 16 := by decide
  have he : lI.gbI.extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 16) := by omega
  simp only [sI, wI, readerOf, lI, lWI, List.find?_cons, hb, h1, h2, h2', hn, decide_false]

/-- **A get on the module's persistent ref opens its window**, from the
load's result, saving the persistent `u`, with encoded bytes before and
after. -/
theorem openI :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sI wI := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesI (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wI, sI, heldOf, List.lookup, e, beq_false_of_ne e]

theorem wI_pendWF : wI.PendingWF :=
  openI.pendWF (GState.PendingWF.nil rfl fun _ => rfl) fun x v l' h _ => by
    simp only [wI, sI, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact ⟨RelySteps.box 0, rfl, by decide⟩

/-- Retention reads the loaded `g` as holding `u` while its window is open. -/
example : wI.logHeap 0x100 = some lI.gbI := rfl

/-! ## A persistent global ref lending its own window (PREF)

A getter that reaches the persistent `g` directly, through its address
(a module's global read in compiled code), holding no reference to it:
its window's lender is `g` itself (`Lender.persistent []`, parking
nothing, `Lender.WinOK`), with no increment of `g` before the get. From
`sJ`, where no thread holds `g`, the get opens (`openJ`), increments the
persistent word (`incJ`, a no-op, `incRefN_zero`) and closes (`closeJ`),
the records well formed throughout (`wJ_pendWF`, `wJ₂_pendWF`), and the
opening is another thread's step in the discipline (`otherJ`, `discJ'`):
`g` and `u` are persistent roots every thread reaches. -/

/-- The loaded state with no thread holding `g`. -/
def sJ : GState := { sI with held := heldOf [] }

def wJ : GState :=
  { sJ with
    V := { sJ.V with heap := sJ.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0]) }
    rd := readerOf lWI
    held := heldOf [(0x40, 1)]
    pend := [.refGet 0x100 0x40 .open (.persistent [])] }

def wJ₂ : GState :=
  { wJ with
    V := { wJ.V with heap := wJ.V.heap.setRc 0x40 (incRefN 0 1) }
    held := heldOf [(0x40, 2)]
    L := [] ++ List.replicate (incSkipped 0 1) (.skippedInc 0x40)
    pend := [.refGet 0x100 0x40 .incd (.persistent [])] }

def wJ₃ : GState :=
  { wJ₂ with
    V := { wJ₂.V with heap := wJ₂.V.heap.set 0x100 lI.gbI }
    rd := readerOf lI
    held := heldOf [(0x40, 1)]
    pend := [] }

theorem lWI_enc : EncodesList A lWI (readerOf lWI) := by decide

/-- **A get on the persistent `g` it reaches directly opens its window**,
`g` its own lender: nothing parked of `g`, the box's reference handed to
the getter. -/
theorem openJ :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sJ wJ := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inr (.inl ⟨rfl, lI.gbI, rfl, rfl⟩), (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesI (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wJ, sJ, heldOf, List.lookup, e, beq_false_of_ne e]

theorem wJ_pendWF : wJ.PendingWF :=
  openJ.pendWF (GState.PendingWF.nil rfl fun _ => rfl) fun x v l' h _ => by
    simp only [wJ, sJ, sI, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact ⟨RelySteps.box 0, rfl, by decide⟩

/-- The self-lent window is well formed: `g` persistent, its own lender. -/
example : (PendingOp.refGet 0x100 0x40 .open (.persistent [])).OK wJ :=
  wJ_pendWF.lender _ (List.mem_singleton_self _)

/-- The increment of the persistent `u`, a no-op. -/
theorem incJ :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) wJ wJ₂ := by
  have hb : BytesAt wJ.rd 0x40 (rcBytes 0) :=
    (lWI_enc.1 (0x40, RelySteps.box 0) (by simp [lWI])).rcBytes
  refine PendStep.getInc (x := 0x100) (w := 0x40) (l := .persistent []) (List.mem_singleton_self _)
    (fun h => absurd h (by decide)) (fun _ => ?_) ?_ rfl rfl rfl rfl rfl ?_
  · refine ⟨RelySteps.box 0, List.not_mem_nil, rfl, show RcRange 0 from ⟨by decide, by decide⟩,
      ⟨RelySteps.box 0, rfl, by decide, show RcRange 0 from ⟨by decide, by decide⟩, hb, by decide,
        fun h => absurd rfl h⟩,
      fun o ho hne => ?_, ⟨RelySteps.box 0, rfl, rfl, fun _ _ => rfl, ?_⟩, rfl⟩
    · cases ho; exact absurd (incRefN_zero 1) hne
    · show BytesAt wJ.rd 0x40 (rcBytes (incRefN 0 1))
      rw [incRefN_zero]; exact hb
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [wJ₂, wJ, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [wJ₂, wJ]

theorem wJ₂_pendWF : wJ₂.PendingWF :=
  incJ.pendWF wJ_pendWF fun _ _ _ h _ => by simp [wJ₂, wJ] at h

/-- The close writes only `g`'s storage. -/
theorem writesJ : WritesOnly wJ₂.rd wJ₃.rd 0x100 (Obj.extent (gPHdr, .sealed .ref 16 [0])) := by
  intro x hx
  have hb : (RelySteps.box 0).encode.length = 16 := by decide
  have h1 : lI.gbI.encode.length = 16 := by decide
  have h2 : Obj.encode (gPHdr, ObjBody.sealed .ref 16 [0]) = g0P.encode := rfl
  have h2' : g0P.encode.length = 16 := by decide
  have he : Obj.extent (gPHdr, ObjBody.sealed .ref 16 [0]) = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 16) := by omega
  simp only [wJ₃, wJ₂, wJ, readerOf, lI, lWI, List.find?_cons, hb, h1, h2, h2', hn, decide_false]

/-- **The close**: the saved word back in `g`'s slot, the getter keeping
the incremented reference to `u`. -/
theorem closeJ :
    PendStep A (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (fun _ => 0) wJ₂ wJ₃ := by
  refine PendStep.getClose (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    (List.mem_singleton_self _) (by simp [wJ₂, wJ, LeanHeap.set, LeanHeap.setRc]) List.not_mem_nil
    (by decide) (fun _ => ⟨List.not_mem_nil, by simp [wJ₂, wJ, sJ, sI, LeanHeap.set, LeanHeap.setRc,
      LeanHeap.ofList, lI], by decide⟩) rfl ?_ rfl rfl rfl rfl rfl rfl ?_ writesJ
    (fun _ => sI_wf.1.1 0x100 lI.gbI rfl)
    (by decide) (fun _ => ⟨({ (RelySteps.box 0).1 with rc := incRefN 0 1 }, (RelySteps.box 0).2),
      by simp [wJ₂, wJ, sJ, sI, LeanHeap.set, LeanHeap.setRc, LeanHeap.ofList, lI],
      show isUnshared (incRefN 0 1) = false by rw [incRefN_zero]; decide, GState.not_marked_nil rfl _⟩)
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [wJ₃, wJ₂, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [wJ₃, wJ₂]

/-- Through the whole get no thread holds `g`, and retention reads `g` as
holding `u` at every state. -/
example : sJ.held 0x100 = 0 ∧ wJ.held 0x100 = 0 ∧ wJ₂.held 0x100 = 0 ∧ wJ₃.held 0x100 = 0 ∧
    sJ.logHeap 0x100 = some lI.gbI ∧ wJ.logHeap 0x100 = some lI.gbI ∧
    wJ₂.logHeap 0x100 = some lI.gbI ∧ wJ₃.logHeap 0x100 = some lI.gbI := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [wJ₂, wJ, sJ, sI, lI, GState.logHeap, GState.getWin, LeanHeap.set, LeanHeap.setRc,
      PendingOp.getWord?, ObjBody.refill]; rfl
  · simp [wJ₃, wJ₂, wJ, GState.logHeap, GState.getWin, LeanHeap.set]

/-- The caller's frame holds nothing: the getter's access to `g` is
through its address alone. -/
def hfJ : Nat → Nat := fun _ => 0

def σJ : RunState := ⟨sJ, fun _ => 0, fun _ => False, fun _ => False, none⟩

def τJ : RunState := ⟨wJ, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem pendHeldJ_eq (q : Nat) : wJ.pendHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wJ, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e]

theorem winHeldJ_eq (q : Nat) : wJ.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wJ, GState.winHeld, PendingOp.winParked, e]

theorem offJ {x : Nat} (e : x ≠ 0x100) : wJ.V.heap x = sJ.V.heap x := by
  simp [wJ, LeanHeap.set, e]

/-- The opening changes `g` alone. -/
theorem changedJ {x : Nat} (hx : sJ.Changed wJ x) : x = 0x100 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (offJ e)) fun hb =>
    hb.eq_of_writes writesI fun z o hz e => by
      have hm := mem_of_lookup (l := lI) hz
      simp only [lI, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

/-- Before the get, a state of the discipline: no thread holds anything,
`g` and `u` persistent. -/
theorem discJ : Discipline (fun _ => False) hfJ σJ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lI) (hl := []) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun q => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lI
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σJ, sJ, sI])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σJ, sJ, sI]) fun _ _ => by simp [σJ, sJ, sI]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **The self-lent opening is another thread's step** (`OtherStep`, its
`EnvStepP.pending`): it changes the persistent `g`, a root every thread
reaches, and produces the box's reference the window parks, which
`OtherStep.notPending` credits. -/
theorem otherJ : OtherStep A [] (fun _ => False) hfJ (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σJ τJ := by
  refine ⟨.pending openJ (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σJ, sJ, sI, GState.writers]), rfl, .inr (.inl openJ),
    fun _ h => absurd h (by simp [σJ, sJ, sI]),
    fun op hl => by
      cases op with
      | refGet x y b l =>
        cases l <;> simp [PendingOp.callLent] at hl
        simp [σJ, τJ, sJ, wJ, sI]
      | _ => simp [PendingOp.callLent] at hl⟩
  · exact Nat.zero_le _
  · rw [GState.markHeld_nil rfl]
    show 0 + 0 + hfJ q + 0 + wJ.pendHeld q + sJ.L.count (.incPending q) ≤
      sJ.held q + min (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (wJ.winHeld q - sJ.winHeld q)
    rw [pendHeldJ_eq, winHeldJ_eq]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfJ, sJ, sI, e]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changedJ hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inr ⟨⟨lI.gbI, rfl, rfl⟩, List.not_mem_nil⟩)))
    · exact .inr (.inl (.root (.inr ⟨⟨RelySteps.box 0, rfl, rfl⟩, List.not_mem_nil⟩)))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [ObjBody.refs] at hy
    · rw [show τJ.g.V.heap x = σJ.g.V.heap x from offJ e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changedJ hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [ObjBody.refs] at hlt
    · rw [show τJ.g.V.heap x = σJ.g.V.heap x from offJ e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- **The discipline after the self-lent opening**, through
`OtherStep.discipline`. -/
theorem discJ' : Discipline (fun _ => False) hfJ τJ := (otherJ.discipline discJ).2.1

/-! ## A put into the slot an open get has emptied (OWN-TAKEPUT)

At `τJ` the persistent ref `g` (`0x100`) holds null: another thread's get
has its window open on it, `g` its own lender (`.persistent []`). A put of
the scalar `3` into `g` is a contract exchange (`RefSwapEffect`: the old
word null, the new not), and every premise of the call's own exchange but
the put's no-window one holds (`RefSwapEffect.ownStepPut`'s `hput`, at `k = .put`): the
call idle, `g` outside `Q₀ = ⊥`, off the deletion list, with no `stale`
slot, reached as a persistent root, the state laid out, and the exchange
`RefSwapOK` (the policy empty, the slot's new word a scalar, `g` on no
lender chain). Yet it is no `OwnRefx`: the open window contradicts
`noWin`. So the general lift, without its put-window premise, would be
false, and the lift asks it of a put. -/

/-- `g` holding the scalar `3`, after the put. -/
def gPut : Obj := (gPHdr, .sealed .ref 16 [3])

def lPut : List (Nat × Obj) := [(0x40, RelySteps.box 0), (0x100, gPut)]

/-- The call's state at `τJ`: it holds nothing, and reads `g` as a global. -/
def cJ : CallState := ⟨wJ.V, wJ.rd, fun _ => 0, [], []⟩

/-- The call's state after the put. -/
def tJ : CallState :=
  ⟨{ wJ.V with heap := wJ.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [3]) }, readerOf lPut,
    fun q => 0 + (ObjBody.sealed .ref 16 [0]).refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    [], []⟩

theorem lWI_ok : HeapListOK A lWI := by decide

theorem wJ_heap : wJ.V.heap = LeanHeap.ofList lWI := by
  funext x
  by_cases e : x = 0x100
  · subst e; rfl
  · by_cases e' : x = 0x40
    · subst e'; rfl
    · simp [wJ, sJ, sI, lI, lWI, LeanHeap.set, LeanHeap.ofList, List.lookup, e,
        beq_false_of_ne e, beq_false_of_ne e']

theorem wJ_wf : wJ.V.WF A wJ.rd := by
  rw [show wJ.V = ⟨wJ.V.heap, [], []⟩ from rfl, wJ_heap]
  exact ⟨encodes_readerOf (by decide) lWI_ok, List.nodup_nil, (fun _ h => by simp at h), by decide,
    fun _ h => by simp at h, lWI_ok.readerOf_within⟩

theorem writesPut : WritesOnly wJ.rd (readerOf lPut) 0x100 (Obj.extent (gPHdr, .sealed .ref 16 [0])) := by
  intro x hx
  have hb : (RelySteps.box 0).encode.length = 16 := by decide
  have h1 : gPut.encode.length = 16 := by decide
  have h2 : Obj.encode (gPHdr, ObjBody.sealed .ref 16 [0]) = g0P.encode := rfl
  have h2' : g0P.encode.length = 16 := by decide
  have he : Obj.extent (gPHdr, ObjBody.sealed .ref 16 [0]) = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 16) := by omega
  simp only [wJ, readerOf, lPut, lWI, List.find?_cons, hb, h1, h2, h2', hn, decide_false]

/-- **The put is a contract exchange** (`RefSwapEffect` at `.put`): the old word null,
the new the scalar `3`, on the atomic path (`g` persistent, at count 0). -/
theorem putEffect : RefSwapEffect A (· = 0x100) .put cJ 0x100 tJ :=
  ⟨(gPHdr, .sealed .ref 16 [0]), 16, 0, 3, readerOf lPut, .root (.inr rfl),
    by simp [cJ, wJ, LeanHeap.set], rfl, ⟨rfl, by decide⟩, .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun q => by rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; exact Nat.zero_le _,
    writesPut, by decide, rfl⟩

/-- **A put into the slot an open get has emptied meets every premise of
the call's own exchange but the put-window one, and is no `OwnRefx`.** -/
theorem put_not_ownRefx :
    RefSwapEffect A (· = 0x100) .put cJ 0x100 tJ ∧ τJ.At cJ ∧ Discipline (fun _ => False) hfJ τJ ∧
      τJ.Laid A hfJ ∧ τJ.g.CallIdle ∧ ¬ (fun _ => False) 0x100 ∧ 0x100 ∉ τJ.g.D ∧
      (∀ z, τJ.g.L.count (.stale 0x100 z) = 0) ∧ CallAccessible hfJ τJ 0x100 ∧
      (∀ o b, τJ.g.V.heap 0x100 = some o → tJ.view.heap 0x100 = some (o.1, b) →
        RefSwapOK [] (fun _ => False) hfJ (fun y => b.refs.count y) τJ.g 0x100 o b) ∧
      (¬ ∀ op ∈ τJ.g.pend, op.getWord? 0x100 = none) ∧
      ∀ (Q₀ : Nat → Prop) (c p : Nat → Nat) (σ' : RunState),
        ¬ ∃ o b, OwnRefx A [] Q₀ (fun _ => False) hfJ c p τJ σ' 0x100 o b := by
  have hop : PendingOp.refGet 0x100 0x40 .open (.persistent []) ∈ τJ.g.pend := List.mem_singleton_self _
  refine ⟨putEffect, ⟨rfl, rfl, rfl, fun _ => by simp [τJ, cJ], (fun _ h => nomatch h),
    (fun _ h => nomatch h), List.nodup_nil⟩, discJ', RunState.Laid.of_laid wJ_wf.laid,
    GState.callIdle_nil rfl, id, List.not_mem_nil, fun _ => rfl,
    .root (.inr ⟨⟨(gPHdr, .sealed .ref 16 [0]), by simp [τJ, wJ, LeanHeap.set], rfl⟩, List.not_mem_nil⟩),
    fun o b ho hb => ?_, fun h => by have := h _ hop; simp [PendingOp.getWord?] at this,
    fun Q₀ c p σ' ⟨o, b, h⟩ => by have := h.noWin _ hop; simp [PendingOp.getWord?] at this⟩
  have e : o = (gPHdr, .sealed .ref 16 [0]) := by
    have : τJ.g.V.heap 0x100 = some (gPHdr, .sealed .ref 16 [0]) := by simp [τJ, wJ, LeanHeap.set]
    rw [this] at ho; cases ho; rfl
  subst e
  have e : b = .sealed .ref 16 [3] := by simp [tJ, LeanHeap.set] at hb; exact hb.symm
  subst e
  refine ⟨⟨16, [0], rfl⟩, by decide, fun y z hy _ => ?_, fun P R hm => ?_, fun _ op hop' => ?_⟩
  · rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide] at hy; simp at hy
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact fun _ _ h => h.elim
  · have : op = .refGet 0x100 0x40 .open (.persistent []) := List.mem_singleton.mp hop'
    subst this; simp [PendingOp.nodes, Lender.nodes]

/-! ## A persistent ref's whole get (PREF)

A get on a persistent ref holding a scalar, `0x81`: the opening, the
increment (of a scalar, nothing), and the close. The ref is at count 0
throughout; physically its slot goes `[0x81] → [0] → [0] → [0x81]`, and as
retention reads it (`GState.logHeap`) it holds `0x81` at every state. -/

def gS : Obj := (gPHdr, .sealed .ref 16 [0x81])

def sS : GState :=
  ⟨⟨.ofList [(0x100, gS)], [], []⟩, fun _ => none, heldOf [(0x100, 1)], [], [], [], [], [], [], []⟩

def wS₁ : GState :=
  { sS with
    V := { sS.V with heap := sS.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0]) }
    pend := [.refGet 0x100 0x81 .open (.parked 0x100)] }

def wS₂ : GState := { wS₁ with pend := [.refGet 0x100 0x81 .incd (.parked 0x100)] }

def wS₃ : GState :=
  { wS₂ with
    V := { wS₂.V with heap := wS₂.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0x81]) }
    pend := [] }

theorem openS :
    PendStep A (fun _ => 0) (fun q => if q = 0x81 ∧ ¬ IsScalar 0x81 then 1 else 0) sS wS₁ := by
  refine PendStep.getOpen (x := 0x100) (w := 0x81) (h := gPHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  funext q; simp [wS₁, IsScalar]

theorem incS :
    PendStep A (fun _ => 0) (fun q => if q = 0x81 ∧ ¬ IsScalar 0x81 then 1 else 0) wS₁ wS₂ := by
  refine PendStep.getInc (x := 0x100) (w := 0x81) (l := .parked 0x100) (List.mem_singleton_self _)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => absurd (by decide) h) ?_ rfl rfl rfl rfl rfl ?_
  · funext q; simp [wS₂, IsScalar]
  · simp [wS₂, wS₁]

theorem closeS :
    PendStep A (fun q => if q = 0x81 ∧ ¬ IsScalar 0x81 then 1 else 0) (fun _ => 0) wS₂ wS₃ := by
  refine PendStep.getClose (x := 0x100) (w := 0x81) (h := gPHdr) (size := 16) (l := .parked 0x100)
    (List.mem_singleton_self _) (by simp [wS₂, wS₁, LeanHeap.set]) List.not_mem_nil (by decide)
    (fun h => absurd (by decide) h) rfl ?_ rfl rfl rfl rfl rfl rfl ?_ (fun _ _ => rfl)
    (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length])) (by decide) (fun h => absurd (by decide) h)
  · funext q; simp [wS₃, IsScalar]
  · simp [wS₃, wS₂]

theorem wS₁_pendWF : wS₁.PendingWF :=
  openS.pendWF (GState.PendingWF.nil rfl fun _ => rfl) fun x v l' h hs => by
    simp only [wS₁, sS, List.cons.injEq, PendingOp.refGet.injEq, and_true] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    exact absurd (by decide) hs

theorem wS₂_pendWF : wS₂.PendingWF :=
  incS.pendWF wS₁_pendWF fun x v l' h _ => by simp [wS₂, wS₁] at h

/-- At every state of the get, retention reads the persistent ref as
holding its word. -/
example : sS.logHeap 0x100 = some gS ∧ wS₁.logHeap 0x100 = some gS ∧
    wS₂.logHeap 0x100 = some gS ∧ wS₃.logHeap 0x100 = some gS := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [wS₃, wS₂, wS₁, gS, GState.logHeap, GState.getWin, LeanHeap.set]

/-- The close carries the logical body back (`PendStep.persistent_log_back`). -/
example : wS₂.logHeap 0x100 = some gS :=
  closeS.persistent_log_back wS₂_pendWF
    (by simp [wS₃, wS₂, wS₁, gS, GState.logHeap, GState.getWin, LeanHeap.set]) rfl

/-! ## A persistent ref's whole get, saving a persistent box (PREF)

A get on the persistent `g` holding the persistent box `u` (`0x40`, count
0): the opening, the increment of `u` (`lean_inc` on a persistent count,
a no-op, `incRefN_zero`), and the close. Physically `g`'s slot goes
`[0x40] → [0] → [0] → [0x40]` and `u`'s count stays 0; as retention reads
it, `g` holds `u` at every state. The reader carries `u`'s count word
alone (`rdU`), which is all the increment reads. -/

def gU : Obj := (gPHdr, .sealed .ref 16 [0x40])

/-- `u`'s count word, the one the increment reads. -/
def rdU : ByteReader := setRcBytes (fun _ => none) 0

def sU : GState :=
  ⟨⟨.ofList [(0x40, RelySteps.box 0), (0x100, gU)], [], []⟩, rdU, heldOf [(0x100, 1)], [], [], [], [],
    [], [], []⟩

def wU₁ : GState :=
  { sU with
    V := { sU.V with heap := sU.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0]) }
    held := heldOf [(0x40, 1), (0x100, 1)]
    pend := [.refGet 0x100 0x40 .open (.parked 0x100)] }

def wU₂ : GState :=
  { wU₁ with
    V := { wU₁.V with heap := wU₁.V.heap.setRc 0x40 (incRefN 0 1) }
    held := heldOf [(0x40, 2), (0x100, 1)]
    L := [] ++ List.replicate (incSkipped 0 1) (.skippedInc 0x40)
    pend := [.refGet 0x100 0x40 .incd (.parked 0x100)] }

def wU₃ : GState :=
  { wU₂ with
    V := { wU₂.V with heap := wU₂.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0x40]) }
    held := heldOf [(0x40, 1), (0x100, 1)]
    pend := [] }

theorem rdU_none {x : Nat} (h : ¬ (0x40 ≤ x ∧ x < 0x44)) : rdU x = none := by
  simp [rdU, setRcBytes, h]

theorem openU :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sU wU₁ := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨.inl rfl, (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => by
      have := h.2.2.1 0 (by simp [hdrBytes_length]); simp [sU, rdU, setRcBytes] at this)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wU₁, sU, heldOf, List.lookup, e, beq_false_of_ne e]

/-- **The increment of the persistent `u`**: a `getInc` whose `lean_inc`
leaves `u`'s count 0 (`incRefN_zero`), its word only read. -/
theorem incU :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) wU₁ wU₂ := by
  refine PendStep.getInc (x := 0x100) (w := 0x40) (l := .parked 0x100) (List.mem_singleton_self _)
    (fun h => absurd h (by decide)) (fun _ => ?_) ?_ rfl rfl rfl rfl rfl ?_
  · refine ⟨RelySteps.box 0, List.not_mem_nil, rfl, show RcRange 0 from ⟨by decide, by decide⟩,
      ⟨RelySteps.box 0, rfl, by decide, show RcRange 0 from ⟨by decide, by decide⟩, setRcBytes_at _ _, by decide, fun h => absurd rfl h⟩,
      fun o ho hne => ?_, ⟨RelySteps.box 0, rfl, rfl, fun _ _ => rfl, ?_⟩, rfl⟩
    · cases ho; exact absurd (incRefN_zero 1) hne
    · show BytesAt rdU 0x40 (rcBytes (incRefN 0 1))
      rw [incRefN_zero]; exact setRcBytes_at _ _
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [wU₂, wU₁, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [wU₂, wU₁]

theorem closeU :
    PendStep A (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (fun _ => 0) wU₂ wU₃ := by
  refine PendStep.getClose (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .parked 0x100)
    (List.mem_singleton_self _) (by simp [wU₂, wU₁, LeanHeap.set, LeanHeap.setRc]) List.not_mem_nil
    (by decide) (fun _ => ⟨List.not_mem_nil, by simp [wU₂, wU₁, sU, LeanHeap.set, LeanHeap.setRc,
      LeanHeap.ofList], by decide⟩) rfl ?_ rfl rfl rfl rfl rfl rfl ?_ (fun _ _ => rfl)
    (fun h => by
      have := h.2.2.1 0 (by simp [hdrBytes_length]); simp [wU₂, wU₁, sU, rdU, setRcBytes] at this)
    (by decide) (fun _ => ⟨({ (RelySteps.box 0).1 with rc := incRefN 0 1 }, (RelySteps.box 0).2),
      by simp [wU₂, wU₁, sU, LeanHeap.set, LeanHeap.setRc, LeanHeap.ofList],
      show isUnshared (incRefN 0 1) = false by rw [incRefN_zero]; decide, GState.not_marked_nil rfl _⟩)
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [wU₃, wU₂, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [wU₃, wU₂]

/-- `u`'s count stays 0 through the increment, and at every state of the
get retention reads `g` as holding `u`. -/
example : wU₂.V.heap 0x40 = some (RelySteps.box 0) ∧ sU.logHeap 0x100 = some gU ∧
    wU₁.logHeap 0x100 = some gU ∧ wU₂.logHeap 0x100 = some gU ∧ wU₃.logHeap 0x100 = some gU := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · simp [wU₂, wU₁, sU, LeanHeap.set, LeanHeap.setRc, LeanHeap.ofList, incRefN_zero]; rfl
  · simp [wU₂, wU₁, sU, gU, GState.logHeap, GState.getWin, LeanHeap.set, LeanHeap.setRc,
      PendingOp.getWord?, ObjBody.refill]
  · simp [wU₃, wU₂, wU₁, sU, gU, GState.logHeap, GState.getWin, LeanHeap.set]


/-! ## The forced changes of PREF's self-lent window, witnessed

`GState.PendingWF.step` and `GState.PendingWF.step_eq` ask of a kept
window's ref, besides its body and its staying non-persistent, that it
stay persistent (`o.1.rc = 0 → o'.1.rc = 0`, from
`GState.PendKept.window`); `PendingOp.OK.lender_or` gains its third
disjunct, a self-lent window. Each is needed: -/

/-- The self-lent window `wJ` with its ref turned multi-threaded. -/
def wJm : GState :=
  { wJ with V := { wJ.V with heap := wJ.V.heap.set 0x100 (⟨-1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0]) } }

/-- **`PendingWF.step`'s premise that a window's persistent ref stays
persistent is needed**: from the self-lent window `wJ` (well formed under
PREF's `PendingOp.OK`; before PREF no window on a count-0 ref was), a
state whose ref is at count -1 meets every other premise of the current
`PendingWF.step` (its `hwin` without the new conjunct: the window's
ref's body kept, its staying non-persistent; shared), yet its window is
not well formed: its ref no longer lends itself. So dropping just the
new conjunct breaks the lemma. -/
theorem pendingWF_step_needs_persistent :
    ∃ g g' : GState, g.PendingWF ∧
      (∀ op ∈ g'.pend, op ∈ g.pend) ∧ (∀ a, g'.pendAcq a = g.pendAcq a) ∧
      (∀ a, g'.L.count (.incPending a) = g.L.count (.incPending a)) ∧
      (∀ op ∈ g.pend, ∀ y ∈ op.nodes, ∀ o, g.V.heap y = some o →
        (∃ o', g'.V.heap y = some o' ∧ o'.2 = o.2 ∧ (o.1.rc = 0 → o'.1.rc = 0)) ∧ y ∉ g'.D ∧
          (∀ z, g'.L.count (.stale y z) = g.L.count (.stale y z)) ∧
          ∀ z, g'.L.count (.edgeInc y z) = g.L.count (.edgeInc y z)) ∧
      (∀ x w b l, .refGet x w b l ∈ g'.pend → ∀ o, g.V.heap x = some o →
        (∃ o', g'.V.heap x = some o' ∧ o'.2 = o.2 ∧ (o.1.rc ≠ 0 → o'.1.rc ≠ 0)) ∧ x ∉ g'.D) ∧
      (∀ x w b l, .refGet x w b l ∈ g'.pend → ∀ y o, (y = x ∨ y = w ∧ ¬ IsScalar w) →
        g.V.heap y = some o → isUnshared o.1.rc = false →
        ∃ o', g'.V.heap y = some o' ∧ isUnshared o'.1.rc = false) ∧
      (∀ x, g'.winCount x ≤ g.winCount x) ∧
      (g'.releasers.Nodup ∧ ∀ t ∈ g'.dels.filterMap DelRun.releaser?, t < threadBound) ∧
      ¬ g'.PendingWF := by
  refine ⟨wJ, wJm, wJ_pendWF, fun _ h => h, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    fun _ => Nat.le_refl _, ⟨wJ_pendWF.relNodup, wJ_pendWF.delLt⟩, fun h => ?_⟩
  · intro op hop y hy
    simp only [wJ, List.mem_singleton] at hop; subst hop
    simp [PendingOp.nodes, Lender.nodes] at hy
  · intro x w b l hm o ho
    simp only [wJm, wJ, List.mem_singleton, PendingOp.refGet.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    have e : wJ.V.heap 0x100 = some (gPHdr, .sealed .ref 16 [0]) := rfl
    rw [e] at ho; cases ho
    exact ⟨⟨_, rfl, rfl, fun h0 => absurd rfl h0⟩, List.not_mem_nil⟩
  · intro x w b l hm y o hy ho _
    simp only [wJm, wJ, List.mem_singleton, PendingOp.refGet.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    rcases hy with rfl | ⟨rfl, -⟩
    · exact ⟨_, rfl, by decide⟩
    · have e : wJm.V.heap 0x40 = wJ.V.heap 0x40 := rfl
      rw [e]; exact ⟨o, ho, by rw [show wJ.V.heap 0x40 = some (RelySteps.box 0) from rfl] at ho; cases ho; decide⟩
  · rcases (h.lender _ (List.mem_singleton_self _)).2.2.2.2.2.1 with hl | ⟨-, o, ho, h0⟩ | ⟨_, hc, -⟩
    · exact hl.1.1 rfl
    · rw [show wJm.V.heap 0x100 = some (⟨-1, 16, 0, Layout.tagRef⟩, .sealed .ref 16 [0]) from rfl] at ho
      cases ho; cases h0
    · cases hc

/-- A self-lent window saving a scalar: the persistent `g` holding
`0x81`, opened with `g` its own lender. -/
def wK : GState := { wS₁ with pend := [.refGet 0x100 0x81 .open (.persistent [])] }

theorem wK_ok : (PendingOp.refGet 0x100 0x81 .open (.persistent [])).OK wK :=
  ⟨by decide, List.not_mem_nil, ⟨gPHdr, 16, rfl, by decide⟩, by decide,
    fun h => absurd (by decide) h, .inr (.inl ⟨rfl, _, rfl, rfl⟩), (fun _ h => by cases h), List.not_mem_nil,
    (fun h => nomatch h), fun _ h => by cases h⟩

/-- A checked window on the scalar is not well formed (`PendingOp.OK`):
its test passed at no count, and no add (`getCommit`) or close
(`getClose`, from `incd`) applies to it. -/
theorem wK_checked_not_ok : ¬ (PendingOp.refGet 0x100 0x81 .checked (.persistent [])).OK wK :=
  fun h => h.2.2.2.2.2.2.2.2.1 rfl (by decide)

/-- **`PendingOp.OK.lender_or`'s third disjunct is needed**: the
self-lent window `wK`, saving a scalar, is well formed, yet parks
nothing and has no objects, so no `Lender.OK` lender fits it (a parked
one parks its object, a chain is not empty), and it is no edge writer. -/
theorem lender_or_needs_self :
    ∃ (g : GState) (op : PendingOp), op.OK g ∧
      ¬ ((∃ (a : Nat) (l : Lender), l.OK g a ∧ op.nodes = l.nodes ∧ ∀ q, l.parkedAt q ≤ op.parked q) ∨
        ∃ w, op = .writer w) := by
  refine ⟨wK, _, wK_ok, ?_⟩
  rintro (⟨a, l, hok, hnl, hpk⟩ | ⟨w, hw⟩)
  · cases l with
    | parked q =>
      have hq : q = a := hok
      subst hq
      have := hpk q
      simp [Lender.parkedAt, PendingOp.parked, IsScalar] at this
    | slot chain =>
      simp only [PendingOp.nodes, Lender.nodes] at hnl; subst hnl
      exact hok.1 rfl
    | persistent chain =>
      simp only [PendingOp.nodes, Lender.nodes] at hnl; subst hnl
      exact hok.1.1 rfl
    | call chain => simp [Lender.OK] at hok
  · cases hw

/-! ## The call's own loan (`Lender.call`, GETWIN-2)

`Lender.WinOK`'s third disjunct: the call's own get, its receiver lent by
the call's own loan, the chain empty (the call holds the ref itself) or a
chain of owning edges to the ref. No acquisition takes this lender
(`Lender.OK`). -/

/-- **The call's loan with an empty chain is a window lender.** -/
theorem winOK_call_nil : Lender.WinOK s 0x100 (.call []) := .inr (.inr ⟨[], rfl, .inl rfl⟩)

/-- **The call's loan along a chain of owning edges is a window lender**: `g`
owns its slot's edge to the box. -/
theorem winOK_call_chain : Lender.WinOK s 0x40 (.call [0x100]) :=
  .inr (.inr ⟨[0x100], rfl, .inr ⟨by simp, fun y hy => by simp at hy; subst hy; simp [s],
    fun k y x _ h => by cases k <;> simp at h, 0x100, rfl, gb, rfl, by decide⟩⟩)

/-- **A chain that does not reach the ref is no window lender**: the box owns
no edge to `g`. -/
theorem not_winOK_call_unreached : ¬ Lender.WinOK s 0x100 (.call [0x40]) := by
  rintro (h | ⟨h, -⟩ | ⟨ch, hch, h | ⟨-, -, -, src, hs, o, ho, hlt⟩⟩)
  · simp [Lender.OK] at h
  · cases h
  · cases hch; cases h
  · cases hch
    simp only [List.getLast?_singleton, Option.some.injEq] at hs; subst hs
    rw [show s.V.heap 0x40 = some (box (-1)) from rfl] at ho; cases ho
    exact absurd hlt (by decide)

/-- **No acquisition takes the call's loan** (`Lender.OK`), even along the
chain `winOK_call_chain` admits for a window. -/
theorem not_ok_call : ¬ Lender.OK s 0x40 (.call [0x100]) := fun h => by simp [Lender.OK] at h

/-! ### `PendingOp.OK.lender_or`'s call disjunct, witnessed

`PendingOp.OK.lender_or` gains its fifth disjunct, the call's own get
window. Here the chain is empty, the call holding the ref itself. A chain
that is not empty refutes main's text too (`.slot chain` parks the chain's
head, which a call-lent window does not park): the test
`CallLoanWitness.lender_or_needs_call_chain`. -/

/-- The persistent `g` holding the scalar `0x81`, its window open and lent
by the call's own loan with an empty chain (the call holds `g`). -/
def wL : GState := { wS₁ with pend := [.refGet 0x100 0x81 .open (.call [])] }

/-- **The opening is a step of the call's own get**: `sS`'s get on `g`,
as `openS`, in the split relation the call's get steps by
(`PendStepX.getOpen`, `OwnGet.step`), its lender the call's loan
(`Lender.WinOK`'s call case). -/
theorem openL :
    PendStepX A (fun _ => 0) (fun q => if q = 0x81 ∧ ¬ IsScalar 0x81 then 1 else 0) sS wL := by
  refine PendStepX.getOpen (x := 0x100) (w := 0x81) (h := gPHdr) (size := 16) (l := .call [])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inr (.inr ⟨[], rfl, .inl rfl⟩), (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  funext q; simp [wL, wS₁, IsScalar]

/-- Its record is well formed (`PendingOp.OK`). -/
theorem wL_ok : (PendingOp.refGet 0x100 0x81 .open (.call [])).OK wL :=
  ⟨by decide, List.not_mem_nil, ⟨gPHdr, 16, rfl, by decide⟩, by decide,
    fun h => absurd (by decide) h, .inr (.inr ⟨[], rfl, .inl rfl⟩), (fun _ h => by cases h),
    List.not_mem_nil, (fun h => nomatch h), fun _ h => by cases h⟩

/-- **`PendingOp.OK.lender_or`'s call disjunct is needed**: the call-lent
window `wL`, from the opening `openL`, is well formed, yet it parks
nothing (its word a scalar) and has no objects, so no `Lender.OK` lender
fits it (a parked one parks its object, a chain is not empty, the call's
loan is no acquisition's), it is no edge writer, its lender is not the
persistent self-lender, and it is no increment check: none of main's four
disjuncts holds. -/
theorem lender_or_needs_call :
    ∃ (g : GState) (op : PendingOp), op.OK g ∧
      ¬ ((∃ (a : Nat) (l : Lender), l.OK g a ∧ op.nodes = l.nodes ∧ ∀ q, l.parkedAt q ≤ op.parked q) ∨
        (∃ w, op = .writer w) ∨ (∃ x w b, op = .refGet x w b (.persistent [])) ∨
          ∃ t a, op = .staleCheck t a) := by
  refine ⟨wL, _, wL_ok, ?_⟩
  rintro (⟨a, l, hok, hnl, hpk⟩ | ⟨w, hw⟩ | ⟨x, w, b, hx⟩ | ⟨t, a, ht⟩)
  · cases l with
    | parked q =>
      have hq : q = a := hok
      subst hq
      have := hpk q
      simp [Lender.parkedAt, PendingOp.parked, IsScalar] at this
    | slot chain =>
      simp only [PendingOp.nodes, Lender.nodes] at hnl; subst hnl
      exact hok.1 rfl
    | persistent chain =>
      simp only [PendingOp.nodes, Lender.nodes] at hnl; subst hnl
      exact hok.1.1 rfl
    | call chain => simp [Lender.OK] at hok
  · cases hw
  · cases hx
  · cases ht

end LeanObjectModelTests.GetWindow
