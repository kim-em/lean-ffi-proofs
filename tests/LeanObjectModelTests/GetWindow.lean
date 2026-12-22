/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps

/-!
# A ref's get window (`PendingOp.refGet`)

The caller's frame holds the multi-threaded ref `g` (`0x100`), whose slot
holds the multi-threaded box `0x40`. Another thread's `lean_st_ref_get`
on `g` has exchanged the slot with null and not yet stored the word back
(`w`: `g`'s slot null, the window `refGet 0x100 0x40 false` in flight).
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
    pend := [.refGet 0x100 0x40 false (.parked 0x100)] }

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

/-- **No slot write of `g` while the window is open**: `EnvStepP.write`'s
last premise fails for it. -/
theorem write_blocked :
    ¬ ((∃ size v, g0.2 = .sealed .ref size v) → ∀ op ∈ w.pend, op.getWord? 0x100 = none) :=
  fun h => by
    have := h ⟨16, [0], rfl⟩ _ (List.mem_singleton_self _)
    simp [PendingOp.getWord?] at this

/-- Two windows on `g`. -/
def w2 : GState := { w with pend := [.refGet 0x100 0x40 false (.parked 0x100), .refGet 0x100 0x40 true (.parked 0x100)] }

theorem two_windows : ¬ (PendingOp.refGet 0x100 0x40 false (.parked 0x100)).OK w2 := fun h => by
  have h1 := h.2.2.2.1
  have : w2.winCount 0x100 = 2 := rfl
  omega

/-- **QREF**: with `g` protected, the window's opening, from `s` to `w`,
fails `EnvStepP.pending`'s premise on the windows a step changes. -/
theorem protected_excluded :
    ¬ ∀ x v b l, w.pend.count (.refGet x v b l) ≠ s.pend.count (.refGet x v b l) → ¬ (x = 0x100) :=
  fun h => h 0x100 0x40 false (.parked 0x100) (by decide) rfl

/-- **A ref with an open window cannot be protected**: no discipline
protects `g` at `w` (`Discipline.winNotQ`), whatever the caller's frame
holds, so `Discipline.protect` asks that no window be open on the object it
protects. -/
theorem protect_forced {Q : Nat → Prop} {hf' : Nat → Nat} {mine : Nat → Nat} {res mk : Nat × Nat → Prop} :
    ¬ Discipline (fun a => Q a ∨ a = 0x100) hf' ⟨w, mine, res, mk⟩ :=
  fun hd => hd.winNotQ 0x100 0x40 false (.parked 0x100) (List.mem_singleton_self _) (.inr rfl)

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
    rfl (by decide) (by decide) List.not_mem_nil ⟨rfl, (fun _ h => by cases h), List.not_mem_nil⟩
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
    pend := [.refGet 0x100 0x40 false (.slot [0x200])] }

/-- The opening, from the borrowed receiver, is a `PendStep` (`getOpen`):
the getter parks the pair (`Lender.parkedAt`), not `g`, and the box's
reference the exchange hands it. -/
theorem borrowed_open :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sB wB := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gHdr) (size := 16) (l := .slot [0x200])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨⟨by simp, by simp [sB, s], fun k y x h1 h2 => ?_, 0x200, rfl, pr, rfl, by decide⟩,
      fun y hy => ?_, by decide⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    (fun _ _ => rfl) (fun h => nomatch h.2.2.1 0 (by simp [hdrBytes_length]))
  · cases k with
    | zero => simp at h2
    | succ k => simp at h1
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
    rw [show sB.V.heap 0x200 = some pr from rfl] at ho; cases ho; cases hb
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [wB, sB, heldOf, List.lookup, e, beq_false_of_ne e]

/-- The getter's parked references are the pair's and the box's: `g`'s
count is the frame's and the pair's field's alone. -/
example : wB.pendHeld 0x200 = 1 ∧ wB.pendHeld 0x40 = 1 ∧ wB.pendHeld 0x100 = 0 := by decide

theorem borrowed_ok : (PendingOp.refGet 0x100 0x40 false (.slot [0x200])).OK wB := by
  refine ⟨by decide, List.not_mem_nil, ⟨gHdr, 16, rfl, by decide⟩, by decide,
    fun _ => ⟨box (-1), rfl, by decide⟩,
    ⟨by simp, by simp [wB, sB, s], fun k y x h1 h2 => ?_, 0x200, rfl, pr, rfl, by decide⟩,
    fun y hy => ?_, by decide⟩
  · cases k with
    | zero => simp at h2
    | succ k => simp at h1
  · simp only [Lender.nodes, List.mem_singleton] at hy; subst hy
    intro o size v cl ho hb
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
    pend := [.refGet 0x100 0x40 false (.parked 0x100)] }

/-- **The opening of a persistent ref's window is a `PendStep`**
(`getOpen`, which asks the ref's count shared, not nonzero). -/
theorem persistent_open :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sP wP := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .parked 0x100)
    rfl (by decide) (by decide) List.not_mem_nil ⟨rfl, (fun _ h => by cases h), List.not_mem_nil⟩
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
theorem persistent_ok : (PendingOp.refGet 0x100 0x40 false (.parked 0x100)).OK wP :=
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

def σD : RunState := ⟨sD, fun _ => 0, fun _ => False, fun _ => False⟩

def τD : RunState := ⟨wD, fun _ => 0, fun _ => False, fun _ => False⟩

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
    rfl (by decide) (by decide) List.not_mem_nil ⟨rfl, (fun _ h => by cases h), List.not_mem_nil⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesD (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wD, wC, w, sD, sC, heldOf, List.lookup, e, beq_false_of_ne e]

/-- Before the get, a state of the discipline protecting nothing: the
call holds nothing, the caller's frame one reference to `g`. -/
theorem discD : Discipline (fun _ => False) hf σD where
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
    fun _ hw _ => absurd hw (by simp [σD, sD, sC, s, GState.writers]), rfl, .inr openD,
    fun _ h => absurd h (by simp [σD, sD, sC, s])⟩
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

end LeanObjectModelTests.GetWindow
