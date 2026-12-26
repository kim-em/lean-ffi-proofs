/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyS

/-!
# `Ref.set` called through `lean_apply_2` (`ApplyRefSet.lean`)

Non-vacuity of the application among other threads (`ApplyAuxI`,
`ApplyDomS`, `ApplyEnvStepsS`, `ApplyAuxI.nestRunS`) at a code whose
execution exchanges a multi-threaded ref: `lean_apply_2(f, g, v)` from
`rs`, `f` (`0x180`) a shared closure (`-2`, held by the call and another
thread) of the code `refSetSpec` (`fun g v => g.set v`, arity 2, nothing
captured), `g` (`0x100`) a multi-threaded ref (`-2`, held by the call and
another thread) holding `w` (`0x40`, at `-2`: `g`'s edge and another
thread's reference), `v` (`0x80`) a shared constructor at `-1` the call
holds. The saturated arm's release of the shared `f` is
`lean_dec_ref(f)` (`-1`); the code then runs `Ref.set g v`:
- `lean_st_ref_swap`'s mark of `v` (`lean_mark_mt`), which returns at
  once on the shared `v` (the fast path: `IRun.mark`'s shared case, the
  lift's segment `MarkSegment`'s empty one, `rSeg_fast`);
- the exchange of `w` for `v` on `g`'s atomic path (`IRun.refSwap`,
  `RefSwapEffect`), the call giving up its reference to `v` to `g`'s slot
  and gaining the slot's reference to `w`;
- `Ref.set`'s drop of the old word `w` (`-1`), and the code's drop of its
  owned argument `g` (`-1`);
returning `box 0`.

What is shown:
- **the code's execution among other threads is a run of the contract
  from its entry** (`rRun`: `IRun` of the four events from
  `CallState.entry`), so the interleaved side is not vacuous; it meets
  `CodeSpec.LegalI` (`rLegal`: it is also the code's sequential
  execution, observed as one with its exchange, `rSeqX`) and, from every callee state of the
  discipline, laid out, with well-formed tokens, at the entry's view
  and bytes, holding exactly the
  arguments, with no token, no marking record, no operation in flight
  and no level protecting anything (the premises of `rLifts`, all met
  at the state the release leaves), what the lift asks (`rLifts`,
  through `IRun.iLifts`: the exchange's `RefSwapOK` from the empty list
  of operations in flight, `v` unmarked and shared, the lift's
  conditions after the exchange from the discipline there), and has a
  lifted run (`rTrace`, `ILifts.trace`);
- **the application** (`rApplyS`), its domain (`rDom`), its realization
  (`rEnv`) and **its nested run** (`rApplyS_run`): from `rs` to `g`
  holding `v` at `-1`, the call holding none of its arguments, idle;
- **the same with another thread's release of `w` inside the code**
  (the last section): after the exchange, the other thread holding `w`
  releases it (an `env` event at `-1`, realized by
  `OtherStep.releaseLive`, `rEnvStepsE`), so the code's drop of the old
  word frees `w` (a `Deletion`, `decw`); the lift (`rLiftsE`, for every
  other threads' step to that view), the lifted run (`rTraceE`) and the
  nested run (`rApplySE_run`) end with `g` holding `v` and `w` freed,
  unlike the solo witness's end (a release before the exchange would
  free `w` too; the fixture fixes the release after it).

Other threads hold references here (to `w`, `g` and `f`). In the first
witness they take no step: every boundary and phase gap is empty, the
execution has no `env` event, and the mark's segment is empty. In the
second, their one step is the release of `w` between the exchange and
the code's drop; the boundaries, the phase and the mark's segment stay
empty. Both are model fixtures of the composition, not scheduling tests
(the tests of `ApplyS.lean` place other threads' steps inside phases). `ExecI` is a
hand-written transcript: that it is what compiled `Ref.set` code
emits, its drop order included, is the separate projection obligation
(`Closure.lean`, `CodeSpec`).

The code's sequential execution is `rIo` (`refSetSpec.Exec`, its
`ExecI` the default, the same): a sequential observation with the
call's own exchanges (`ICallObs.SeqX`, REFST-SETTEST: the mark returning
as `lean_mark_mt` does alone, the exchange, the drops; `rSeqX`), so
`CodeSpec.LegalI`'s sequential clause holds of it, not vacuously. The
code of the second witness is the same code: its sequential execution
is the same (`refSetSpecE.Exec` is `refSetSpec.Exec`), and its
executions among other threads are that one and the interleaving with
the release (`refSetSpecE.ExecI`). The single-threaded `Ref.set`, the
exchange an in-place store into an unshared ref
(`RefSwapEffect.ownRefUpd`), is `RefST.lean`'s as a code and
`ApplyRefSetST.lean`'s through `lean_apply_2`.

The mark is the fast path only: `v` is shared, so `lean_mark_mt` returns
at once and the segment is empty (`MarkSegment`'s first case). The
walking case, a mark of an unshared `v` whose walk interleaves with the
other threads' steps, is A3d-4W-b's (`ApplyRefSetWalk.lean`, PR #182).
-/

namespace LeanObjectModelTests.ApplyRefSet

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release LeanObjectModelTests.ApplyI LeanObjectModelTests.ApplyS

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The objects and their heaps -/

/-- A constructor with no field at `r`: `w` (`0x40`) and `v` (`0x80`). -/
def wO (r : Int) : Obj := (⟨r, 8, 0, 0⟩, .ctor [] [])

/-- The ref `g` at `r`, holding `x`. -/
def gO (r : Int) (x : Nat) : Obj := (⟨r, 16, 0, OpaqueKind.ref.tag⟩, .sealed .ref 16 [x])

/-- The closure `f` at `r`: the code at `0x5000`, arity 2, nothing captured. -/
def fO (r : Int) : Obj := (⟨r, 0, 0, Layout.tagClosure⟩, .closure 0x5000 2 [])

def rl (a b c d : Int) (x : Nat) : List (Nat × Obj) :=
  [(0x40, wO a), (0x80, wO b), (0x100, gO c x), (0x180, fO d)]

/-- The heaps of the run: the four objects at the counts `a`, `b`, `c`,
`d`, `g` holding `x`. -/
def rH (a b c d : Int) (x : Nat) : LeanHeap := .ofList (rl a b c d x)

theorem rH_some {a b c d : Int} {x y : Nat} {o : Obj} (h : rH a b c d x y = some o) :
    (y = 0x40 ∧ o = wO a) ∨ (y = 0x80 ∧ o = wO b) ∨ (y = 0x100 ∧ o = gO c x) ∨
      (y = 0x180 ∧ o = fO d) := by
  simp only [rH, rl, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr (.inl ⟨by simpa using he, rfl⟩))
      · split at h
        · next he => cases h; exact .inr (.inr (.inr ⟨by simpa using he, rfl⟩))
        · cases h

theorem rH_ne {a b c d : Int} {x y : Nat} (h1 : y ≠ 0x40) (h2 : y ≠ 0x80) (h3 : y ≠ 0x100)
    (h4 : y ≠ 0x180) : rH a b c d x y = none := by
  have b1 : (y == 0x40) = false := beq_false_of_ne h1
  have b2 : (y == 0x80) = false := beq_false_of_ne h2
  have b3 : (y == 0x100) = false := beq_false_of_ne h3
  have b4 : (y == 0x180) = false := beq_false_of_ne h4
  simp [rH, rl, LeanHeap.ofList, List.lookup, b1, b2, b3, b4]

theorem rH_setRc40 (a b c d : Int) (x : Nat) (a' : Int) :
    (rH a b c d x).setRc 0x40 a' = rH a' b c d x := by
  funext y
  unfold LeanHeap.setRc
  split
  · next h => subst h; rfl
  · next h =>
    have b1 : (y == 0x40) = false := beq_false_of_ne h
    simp [rH, rl, LeanHeap.ofList, List.lookup, b1]

theorem rH_setRc100 (a b c d : Int) (x : Nat) (c' : Int) :
    (rH a b c d x).setRc 0x100 c' = rH a b c' d x := by
  funext y
  unfold LeanHeap.setRc
  split
  · next h => subst h; rfl
  · next h =>
    have b3 : (y == 0x100) = false := beq_false_of_ne h
    simp [rH, rl, LeanHeap.ofList, List.lookup, b3]

theorem rH_setRc180 (a b c d : Int) (x : Nat) (d' : Int) :
    (rH a b c d x).setRc 0x180 d' = rH a b c d' x := by
  funext y
  unfold LeanHeap.setRc
  split
  · next h => subst h; rfl
  · next h =>
    have b4 : (y == 0x180) = false := beq_false_of_ne h
    simp [rH, rl, LeanHeap.ofList, List.lookup, b4]

theorem rH_set100 (a b c d : Int) (x x' : Nat) :
    (rH a b c d x).set 0x100 (gO c x') = rH a b c d x' := by
  funext y
  unfold LeanHeap.set
  split
  · next h => subst h; rfl
  · next h =>
    have b3 : (y == 0x100) = false := beq_false_of_ne h
    simp [rH, rl, LeanHeap.ofList, List.lookup, b3]

/-- No object of the run is a task. -/
theorem rH_notask {a b c d : Int} {x y : Nat} {o : Obj} (h : rH a b c d x y = some o)
    (size : Nat) (fs : List Nat) : o.2 ≠ .sealed .task size fs := by
  rcases rH_some h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro e <;> cases e

/-- What owning edges reach from an object of no field is that object. -/
theorem ownedReach_leaf {H : LeanHeap} {L : List InFlight} {P : Nat → Prop} {r z : Nat}
    (hH : ∀ o, H r = some o → o.2.refs = []) (h : OwnedReach H L P (· = r) z) : z = r := by
  induction h with
  | root e => exact e
  | edge _ hy hlt _ ih =>
    subst ih
    rw [hH _ hy] at hlt
    exact absurd hlt (Nat.not_lt_zero _)

/-- A traversal reaches nothing from a root whose count it rejects. -/
theorem markReach_root {P : Int → Bool} {H : LeanHeap} {r c : Nat} (h : MarkReach P H r c) :
    ∃ o, H r = some o ∧ P o.1.rc = true := by
  induction h with
  | root ho hp => exact ⟨_, ho, hp⟩
  | child _ _ _ _ _ ih => exact ih

/-! ## The views and bytes -/

def rblocks : List (Nat × Nat) := [(0x40, 8), (0x80, 8), (0x100, 16), (0x180, (fO 0).extent)]

/-- At the application's start. -/
def V₀ : AllocView := ⟨rH (-2) (-1) (-2) (-2) 0x40, [], rblocks⟩

def rd₀ : ByteReader := readerOf (rl (-2) (-1) (-2) (-2) 0x40)

/-- After the release's `lean_dec_ref(f)` (`-1`): the code's entry. -/
def V₁ : AllocView := { V₀ with heap := V₀.heap.setRc 0x180 (-1) }

def rd₁ : ByteReader := writeBytes rd₀ 0x180 (rcBytes (-1))

/-- After the exchange: `g` holds `v`. -/
def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x100 (gO (-2) 0x80) }

def rd₂ : ByteReader := writeBytes rd₁ 0x100 (gO (-2) 0x80).encode

/-- `w` live at `-1`, `g` holding `v`: in the solo witness after
`Ref.set`'s drop of `w`, in the second after the other thread's release
of it (before the call's drop). -/
def V₃ : AllocView := { V₂ with heap := V₂.heap.setRc 0x40 (-1) }

def rd₃ : ByteReader := writeBytes rd₂ 0x40 (rcBytes (-1))

/-- After the code's drop of `g` (`-1`). -/
def V₄ : AllocView := { V₃ with heap := V₃.heap.setRc 0x100 (-1) }

def rd₄ : ByteReader := writeBytes rd₃ 0x100 (rcBytes (-1))

theorem V₁_heap : V₁.heap = rH (-2) (-1) (-2) (-1) 0x40 := rH_setRc180 _ _ _ _ _ _

theorem V₂_heap : V₂.heap = rH (-2) (-1) (-2) (-1) 0x80 := by
  show V₁.heap.set 0x100 (gO (-2) 0x80) = _
  rw [V₁_heap, rH_set100]

theorem V₃_heap : V₃.heap = rH (-1) (-1) (-2) (-1) 0x80 := by
  show V₂.heap.setRc 0x40 (-1) = _
  rw [V₂_heap, rH_setRc40]

theorem V₄_heap : V₄.heap = rH (-1) (-1) (-1) (-1) 0x80 := by
  show V₃.heap.setRc 0x100 (-1) = _
  rw [V₃_heap, rH_setRc100]

/-! ## The caller's state -/

def rheldL : List (Nat × Nat) := [(0x40, 1), (0x80, 1), (0x100, 2), (0x180, 2)]

def rmineL : List (Nat × Nat) := [(0x80, 1), (0x100, 1), (0x180, 1)]

/-- The call holds `f`, `g` and `v`; another thread `w`, `g` and `f`. -/
def rs : RunState :=
  ⟨⟨V₀, rd₀, heldOf rheldL, [], [], [], [], [], [], []⟩, heldOf rmineL, fun _ => False, fun _ => False, none⟩

theorem rwf : V₀.WF A rd₀ := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList (rl (-2) (-1) (-2) (-2) 0x40) b.1).any
        fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ rl (-2) (-1) (-2) (-2) 0x40, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (rl (-2) (-1) (-2) (-2) 0x40) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

theorem rheldOf_keys {l : List (Nat × Nat)} {q : Nat}
    (hl : ∀ p ∈ l, p.1 ∈ [0x40, 0x80, 0x100, 0x180])
    (hq : q ∉ [0x40, 0x80, 0x100, 0x180]) : heldOf l q = 0 := by
  unfold heldOf
  cases e : l.lookup q with
  | none => rfl
  | some n => exact absurd (hl _ (mem_of_lookup e)) hq

theorem rle (q : Nat) : rs.mine q + thf q ≤ rs.g.held q := by
  by_cases h : q ∈ [0x40, 0x80, 0x100, 0x180]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · show heldOf rmineL q + 0 ≤ heldOf rheldL q
    rw [rheldOf_keys (by decide) h]; exact Nat.zero_le _

theorem rdisc : Discipline tQ thf rs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V₀ (heldOf rheldL) [] [] from
    ⟨globalCount_of_check (l := rl (-2) (-1) (-2) (-2) 0x40) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_allShared (rl (-2) (-1) (-2) (-2) 0x40)
  markHeld_le := RunState.markHeld_le_of_nil rfl rle
  committed := RunState.committed_of_nil rfl rle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (rl (-2) (-1) (-2) (-2) 0x40)
  present _ ha := ha.elim
  notDeleting _ _ h := by cases h
  retained _ _ ha _ _ := ha.elim
  owned _ _ ha _ _ := ha.elim
  staleSource _ _ h := absurd h (by simp [rs])
  pendingEdge := .of_nil (by simp [rs]) fun _ _ => by simp [rs]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem rlaid : rs.Laid A thf := rwf.laid.laidOff

theorem rtoks : rs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [rs, V₀] at hb

/-! ## The code's execution among other threads -/

/-- The code's arguments: `g`, then `v`. -/
def rxs : List Nat := [0x100, 0x80]

/-- After the exchange: the call holds `w`, `g` holds `v`. -/
def t₁ : CallState :=
  ⟨V₂, rd₂, fun q => argRefs rxs q + (gO (-2) 0x40).2.refs.count q -
    (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

/-- After `Ref.set`'s drop of `w`. -/
def t₂ : CallState := ⟨V₃, rd₃, fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After the code's drop of `g`: the call holds nothing. -/
def t₃ : CallState := ⟨V₄, rd₄, fun q => t₂.held q - if q = 0x100 then 1 else 0, [], []⟩

/-- The code's events: the mark of `v` (returning at once), the exchange,
the two drops. -/
def rEvents : List CallEvent := [.mark 0x80 [] V₁ rd₁, .refSwap .swap 0x100 t₁, .own t₂, .own t₃]

def rIo : ICallObs := ⟨rEvents, none⟩

/-- **`fun g v => g.set v`**: the one execution `rIo` from the entry at
`V₁` and `rd₁`, returning `box 0`, sequential (its exchange the call's
own, `ICallObs.SeqX`) and so among other threads (`ExecI`'s default). -/
def refSetSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = rxs ∧ V = V₁ ∧ rd = rd₁ ∧ io = rIo ∧ out = .ok (box 0, V₄, rd₄)

theorem refs_g80 : (ObjBody.sealed .ref 16 [0x80]).refs = [0x80] := by decide

theorem refs_g40 : (gO (-2) 0x40).2.refs = [0x40] := by decide

theorem argRefs_rxs {q : Nat} (h2 : q ≠ 0x80) (h3 : q ≠ 0x100) : argRefs rxs q = 0 := by
  unfold argRefs
  split
  · rfl
  · exact List.count_eq_zero.mpr (by simp [rxs, h2, h3])

theorem t₁_held_ne {q : Nat} (h1 : q ≠ 0x40) (h2 : q ≠ 0x80) (h3 : q ≠ 0x100) : t₁.held q = 0 := by
  show argRefs rxs q + (gO (-2) 0x40).2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = 0
  rw [argRefs_rxs h2 h3, refs_g40, List.count_eq_zero.mpr (by simpa using h1)]
  simp

/-- At the end the call holds nothing: `box 0`'s references. -/
theorem t₃_held : t₃.held = resultRefs (box 0) := funext fun q => by
  have hr : resultRefs (box 0) q = 0 := by simp [resultRefs, box_isScalar]
  rw [hr]
  by_cases h1 : q = 0x40
  · subst h1; decide
  by_cases h2 : q = 0x80
  · subst h2; decide
  by_cases h3 : q = 0x100
  · subst h3; decide
  show t₁.held q - (if q = 0x40 then 1 else 0) - (if q = 0x100 then 1 else 0) = 0
  rw [t₁_held_ne h1 h2 h3]
  simp

/-- `v` is shared: its mark returns at once, marking nothing. -/
theorem markPre : MarkMtPre 0x80 V₁ := by
  refine ⟨.inr (show (V₁.heap 0x80).isSome from rfl), fun M hM c hc => ?_⟩
  obtain ⟨o, ho, hu⟩ := markReach_root (hM.sound c hc)
  rw [show V₁.heap 0x80 = some (wO (-1)) from rfl] at ho
  cases ho
  exact absurd hu (by decide)

theorem markRet : MarkRet V₁.heap rd₁ 0x80 [] V₁.heap rd₁ :=
  ⟨{ MarkWalk.start V₁.heap 0x80 with todo := [] },
    .step (.skip rfl (.inr ⟨wO (-1), rfl, by decide⟩)) (.refl _), rfl, rfl,
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩⟩

theorem swapWrites : WritesOnly rd₁ rd₂ 0x100 (gO (-2) 0x40).extent := fun x hx =>
  writeBytes_writesOnly rd₁ 0x100 _ x (by
    have : (gO (-2) 0x80).encode.length = 16 := by decide
    have : (gO (-2) 0x40).extent = 16 := by decide
    omega)

/-- **`Ref.set g v` on the multi-threaded `g`: the contract's exchange**
of `w` for `v`, `v` shared (what its mark returns). -/
theorem swapEffect : RefSwapEffect A (fun _ => False) .swap (CallState.entry rxs V₁ rd₁) 0x100 t₁ :=
  ⟨gO (-2) 0x40, 16, 0x40, 0x80, rd₂, .root (.inl (show 0 < argRefs rxs 0x100 by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inl ⟨by decide, .inr (.inr ⟨wO (-1), rfl, by decide⟩)⟩, fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ argRefs rxs q
      rw [refs_g80]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [Ne.symm h],
    swapWrites, by decide, rfl⟩

theorem dec40 : DecRef 0x40 V₂ rd₂ (.ok (V₃, rd₃)) :=
  ⟨wO (-2), rfl, by
    rw [show decRef (wO (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨wO (-2), rfl, rfl, fun x hx => writeBytes_writesOnly rd₂ 0x40 (rcBytes (-1)) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩

theorem dec100 : DecRef 0x100 V₃ rd₃ (.ok (V₄, rd₄)) :=
  ⟨gO (-2) 0x80, rfl, by
    rw [show decRef (gO (-2) 0x80).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨gO (-2) 0x80, rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₃ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem taskFree_of {H : LeanHeap} {a b c d : Int} {x y : Nat} (hH : H = rH a b c d x) :
    TaskFree H y := fun _ _ o ho _ => by subst hH; exact rH_notask ho

/-- **The execution is a run of the contract from the entry** (`IRun`):
the mark's fast path, the exchange, the two drops. -/
theorem rRun {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry rxs V₁ rd₁) rEvents t₃ :=
  .mark (.inr (show 0 < argRefs rxs 0x80 by decide)) (by decide) markPre (fun _ => ⟨rfl, rfl⟩) markRet
    (.refSwap swapEffect
      (.own (.drop (show 0 < t₁.held 0x40 by decide) (taskFree_of V₂_heap) dec40)
        (.own (.drop (show 0 < t₂.held 0x100 by decide) (taskFree_of V₃_heap) dec100) (.nil _))))

/-- `lean_mark_mt` of the shared `v`, alone: it marks nothing and
returns the view and bytes it started at. -/
theorem markMtRet : MarkMtResult 0x80 V₁ rd₁ (.ret V₁ rd₁) :=
  ⟨[], ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun o ho hu => by
      rw [show V₁.heap 0x80 = some (wO (-1)) from rfl] at ho
      cases ho; exact absurd hu (by decide),
    fun _ h => absurd h List.not_mem_nil⟩,
    by rw [LeanHeap.markRc_nil], fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩

/-- **The execution is a sequential one, its exchange admitted**
(`ICallObs.SeqX`): the mark returns as `lean_mark_mt` does alone
(`markMtRet`), then the exchange and the two drops, the call's own; no
end. -/
theorem rSeqX : rIo.SeqX (CallState.entry rxs V₁ rd₁) :=
  ⟨⟨markMtRet, trivial⟩, fun _ h => nomatch h⟩

/-- **The code is legal among other threads** (`CodeSpec.LegalI`): its
one execution is sequential with its exchange (`rSeqX`), and ends as
`ICallPost` asks, asking for no storage. -/
theorem rLegal (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    refSetSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact rSeqX
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, t₃, rRun, rfl, rfl, t₃_held, rfl, rfl⟩, by decide⟩

/-! ## What the lift asks of it -/

/-- **The mark of the shared `v` is the fast path**: from a state with
no marking record (of any thread's, `marks = []`) at `V₁`, every segment
of it is empty (the walk's start asks an unshared root). -/
theorem rSeg_fast {Ψ : RetPolicy} {hf : Nat → Nat} {κ τ : RunState} (hV : κ.g.V = V₁)
    (hmk : κ.g.marks = []) (hS : MarkSegment A Ψ tQ tQ hf 0x80 [] κ τ) : τ = κ := by
  rcases hS with ⟨-, -, ⟨-, -, rfl, -⟩ | ⟨_, _, _, _, _, _, s₀, _, hst, hb₀, ⟨r, hr, -, hw⟩, -⟩⟩
  · rfl
  · obtain ⟨-, -, step⟩ := hst.busy (.inr hb₀)
    cases step with
    | start hw0 hu0 _ _ _ _ _ _ _ _ _ _ _ _ hmk' _ _ =>
      rw [hmk', hmk] at hr
      simp only [List.nil_append, List.mem_singleton] at hr
      subst hr
      subst hw
      rw [hV, show V₁.heap 0x80 = some (wO (-1)) from rfl] at hw0
      cases hw0
      exact absurd hu0 (by decide)
    | step hi => simp [hmk] at hi
    | fail hi => simp [hmk] at hi
    | finish hi => simp [hmk] at hi

/-- **What the lift asks of the execution** (`ILifts`, through
`IRun.iLifts`), from every callee state of the discipline, laid out,
with well-formed tokens, at the entry's view and bytes, holding exactly the arguments and no token,
with no marking record (of any thread's) and no operation in flight,
under a policy whose levels protect nothing: the mark's segment empty (`rSeg_fast`); the
exchange outside `Q₀`, its `RefSwapOK` (a ref at a multi-threaded count;
`v`, which has no field, shared and unmarked; no level protecting
anything; no operation in flight, so none borrowing through `g`'s
slot); the lift's conditions after it from the discipline there; and
the end `K`, asked to hold at every state whose view is the drops'
(`V₄`). -/
theorem rLifts {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {K : RunState → Prop}
    (hK : ∀ τ : RunState, τ.g.V = V₄ → K τ) (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILifts A Ψ tQ tQ hf (fun _ => False) (fun τ _ => τ.g.CallIdle ∧ K τ) κ
      (CallState.entry rxs κ.g.V κ.g.rd) rEvents := by
  rw [hV, hrd]
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (rRun (E := E)).iLifts (Ψ := Ψ) (fun _ h => h) hA hd hl ht (fun _ => GState.callIdle_nil hmk)
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h) ⟨.inr fun _ _ _ _ h => h, ?_⟩
  intro τ hS _ _ _ _ _ _
  obtain rfl := rSeg_fast hV hmk hS
  refine ⟨fun _ _ h => (by cases h), ?_⟩
  dsimp only [IRestartsP]
  refine ⟨fun h => h, fun _ h => h.elim, fun o b ho hb => ⟨fun _ => ⟨?_, fun e => nomatch e⟩, fun h => ?_⟩,
    fun hd₁ _ _ hA₁ => ⟨fun _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ⟨GState.callIdle_nil hmk, hK _ rfl⟩⟩⟩
  · rw [hV, show V₁.heap 0x100 = some (gO (-2) 0x40) from rfl] at ho
    cases ho
    rw [show t₁.view.heap 0x100 = some (gO (-2) 0x80) from rfl] at hb
    cases hb
    refine ⟨⟨16, [0x40], rfl⟩, by decide, fun y z hy hr => ?_, fun P R hm a _ hP => ?_,
      fun _ op hop => by rw [hpend] at hop; cases hop⟩
    · rw [refs_g80] at hy
      obtain rfl := List.mem_singleton.mp (List.count_pos_iff.mp hy)
      obtain rfl := ownedReach_leaf (fun o ho => by
        rw [hV, show V₁.heap 0x80 = some (wO (-1)) from rfl] at ho
        cases ho; rfl) hr
      exact ⟨wO (-1), by rw [hV]; rfl, by decide, GState.not_marked_nil hmk _⟩
    · rcases List.mem_cons.mp hm with e | hm
      · cases e; exact hP.elim
      · exact (hΨ P R hm a hP).elim
  · rw [hV, show V₁.heap 0x100 = some (gO (-2) 0x40) from rfl] at ho
    cases ho; exact absurd h (by decide)
  · refine ⟨hd₁.callReads_of_at hA₁ (fun _ h => h.elim), fun c _ o ho _ => ?_, fun _ h => h.elim,
      fun _ _ h => h.elim, fun c o ho => ?_⟩
    · rw [show t₁.view.heap = V₂.heap from rfl, V₂_heap] at ho
      rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
      · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
      · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
      · exact ⟨show (0x180, (fO (-1)).extent) ∈ V₂.blocks by decide, by unfold Packable; decide⟩
    · rw [show t₁.view.heap = V₂.heap from rfl, V₂_heap] at ho
      rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

/-- **The shared root's fast path through `MarkSegment.iRun_of_laid`**:
from every callee state of the discipline, laid out, at the entry's view
and bytes, holding exactly the arguments and no token, with no marking
record, the empty segment of the mark of the shared `v` is `rRun`'s mark
event, its `MarkMtPre` the segment's (a live root, shared, so none of
its `MarkSet` sealed external) rather than `markPre`'s, and its scalar
premise the layout's. -/
example {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) :
    IRun E (fun _ => False) (CallState.entry rxs V₁ rd₁) rEvents t₃ := by
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hS : MarkSegment A [] tQ tQ hf 0x80 [] κ κ :=
    ⟨GState.callIdle_nil hmk, GState.callIdle_nil hmk,
      .inl ⟨.inr ⟨wO (-1), by rw [hV]; rfl, by decide⟩, by decide, rfl, rfl⟩⟩
  have hI := hS.iRun_of_laid (E := E) (G := fun _ => False) (evs := rEvents.tail) (u := t₃)
    (fun _ h => h) (fun _ h h' => absurd h h') hd hl hA (.inr (show 0 < argRefs rxs 0x80 by decide))
    (by
      rw [hV, hrd]
      exact .refSwap swapEffect
        (.own (.drop (show 0 < t₁.held 0x40 by decide) (taskFree_of V₂_heap) dec40)
          (.own (.drop (show 0 < t₂.held 0x100 by decide) (taskFree_of V₃_heap) dec100) (.nil _))))
  rw [hV, hrd] at hI
  exact hI

/-- The other threads' steps the execution takes: none, its mark's
segment the empty one. -/
theorem rEnvSteps {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = V₁)
    (hrd : κ.g.rd = rd₁) (hmk : κ.g.marks = []) :
    IEnvSteps A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents := by
  rw [hV, hrd]
  exact ⟨κ, ⟨GState.callIdle_nil hmk, GState.callIdle_nil hmk,
      .inl ⟨.inr ⟨wO (-1), by rw [hV]; rfl, by decide⟩, by decide, rfl, rfl⟩⟩, hV, hrd,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- **The lifted run of the execution** (`ILifts.trace`), under
`rLifts`' premises (the discipline, laid out, well-formed tokens, the
entry's view and bytes, exactly the arguments,
no token, no marking record, no operation in flight, no level
protecting anything): a run of the callee's own steps from the entry,
the mark's segment empty. -/
theorem rTrace {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ τ, ILiftTrace A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents τ := by
  have hA : κ.At (CallState.entry rxs κ.g.V κ.g.rd) :=
    ⟨rfl, rfl, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hI := rLifts (E := E) (K := fun _ => True) (fun _ _ => trivial) hΨ hV hrd hm hmt hmk hpend hd hl ht
  have hR : IRun E (fun _ => False) (CallState.entry rxs κ.g.V κ.g.rd) rEvents t₃ := by
    rw [hV, hrd]; exact rRun
  exact ILifts.trace (fun _ h => h) (fun _ h => h.elim) hR hI (rEnvSteps hV hrd hmk) hA hd hl ht

/-! ## The application -/

/-- The code of `f`. -/
def rSpecs : CodeSpecs := fun fn => if fn = 0x5000 then some refSetSpec else none

theorem rProg : ApplyPhaseProg (.exact 0x180) (V₀, rd₀) = some [.dec 0x180] := rfl

/-- The release's `lean_dec_ref(f)`, `-2` to `-1`. -/
theorem decf : DecRef 0x180 V₀ rd₀ (.ok (V₁, rd₁)) :=
  ⟨fO (-2), rfl, by
    rw [show decRef (fO (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨fO (-2), rfl, rfl, fun x hx => writeBytes_writesOnly rd₀ 0x180 (rcBytes (-1)) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩

def rlog : ApplyPhaseLog := [([], (V₁, rd₁))]

/-- The transcript: no other threads' step anywhere; the code's
execution `rIo`. -/
def rObs : ApplyObsI ApplyPhaseLog := .exact ⟨[], rlog, (V₁, rd₁)⟩ ⟨0x5000, 2, []⟩ [] rIo (box 0) (V₄, rd₄) []

theorem rExecI : refSetSpec.ExecI ([] ++ rxs) V₁ rd₁ rIo (.ok (box 0, V₄, rd₄)) :=
  show rxs = rxs ∧ V₁ = V₁ ∧ rd₁ = rd₁ ∧ rIo = rIo ∧ _ = _ from ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`lean_apply_2(f, g, v)`, the code `Ref.set g v`**: `f` released,
the code's execution among other threads `rIo`, `box 0` returned with `g`
holding `v`. -/
theorem rApplyS (E : RuntimeEnv A) :
    ApplyAuxI rSpecs (ApplyPhaseS A E) 1 0x180 rxs (V₀, rd₀) rObs (.ok (box 0, V₄, rd₄)) :=
  .exact (hdr := (fO (-2)).1) (by decide) rfl (by decide)
    ⟨[.dec 0x180], (V₁, rd₁), rProg, rfl, by simp [rlog], .cons decf (.nil _), fun _ _ _ h => by cases h⟩
    ⟨refSetSpec, rfl, trivial, rExecI⟩

/-- No other threads' step inside the phase. -/
def rBi : ApplyStepPolicy := fun _ _ _ => False

/-- The continuation: `g` holds `v`, at `-1`. -/
def rP : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x100 = some (gO (-1) 0x80)

theorem hΨ₁ : ∀ P R, (P, R) ∈ [(tQ, thf)] → ∀ a, ¬ P a := fun _ _ hm _ hP => by
  cases List.mem_singleton.mp hm; exact hP

/-- **Its domain**: the release's `DropDom` (`f` not exhausted), the
code's contract among other threads at the release's end (`rLegal`,
`rLifts`), and the continuation at every end of the code. -/
theorem rDom (E : RuntimeEnv A) :
    ApplyDomS A [] tQ tQ thf rSpecs E (fun _ es => es = []) rBi rP 1 rs 0x180 rxs := by
  intro es s hB htr _
  subst hB; cases htr
  rw [iteF (show ¬ IsScalar 0x180 by decide)]
  intro hdr fn ar fixed ho
  rw [show rs.g.V.heap 0x180 = some (fO (-2)) from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 2 rxs.length = .exact by decide]
  intro ps hps
  obtain rfl := Option.some.inj (rProg.symm.trans hps)
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨⟨fun c hc => absurd hc (no_exhaust (o := fO (-2)) rfl (by decide) c), fun _ _ hx => hx.elim⟩,
    fun u' hpost _ _ spec hS es e' hB htr' => ?_⟩
  subst hB; cases htr'
  simp only [rSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨L₂, -, rfl⟩ := hpost
  intro hd hl ht _ _ _ _ hmt _
  refine ⟨rLegal E _ _ _, fun io g V₂ rd₂ hx => ?_⟩
  obtain ⟨-, hV, hrd, rfl, -⟩ := hx
  exact rLifts (E := E) (fun τ hτ es u hB htr => by
      subst hB; cases htr
      show τ.g.V.heap 0x100 = some (gO (-1) 0x80)
      rw [hτ]; rfl)
    hΨ₁ hV hrd rfl hmt rfl rfl hd hl ht

theorem rargs (q : Nat) : argRefs (0x180 :: rxs) q ≤ rs.mine q := by
  by_cases e1 : q = 0x80
  · subst e1; decide
  by_cases e2 : q = 0x100
  · subst e2; decide
  by_cases e3 : q = 0x180
  · subst e3; decide
  unfold argRefs
  split
  · exact Nat.zero_le _
  · rw [List.count_eq_zero.mpr (by simp [rxs, e1, e2, e3])]
    exact Nat.zero_le _

/-- **The transcript realized**: no other threads' step, and the code's
execution a lifted run of the callee's from the state the release
leaves (`rTrace`). -/
theorem rEnv (E₀ : RuntimeEnv A) : ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) rBi rs 0x180 rxs rObs := by
  refine ⟨rfl, rs, .nil _, fun _ _ ps hps => ?_⟩
  obtain rfl := Option.some.inj (rProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost _ => ?_⟩
  obtain ⟨L₂, -, hu⟩ := hpost
  have hV : u'.g.V = V₁ := by rw [hu]
  have hrd : u'.g.rd = rd₁ := by rw [hu]
  have hmk : u'.g.marks = [] := by rw [hu]; rfl
  have hpend : u'.g.pend = [] := by rw [hu]; rfl
  have hm : u'.mine = fun q => rs.mine q - single 0x180 q := by rw [hu]
  refine ⟨rfl, _, .nil _, fun ⟨hd, hl, ht, hi⟩ => ?_⟩
  have ha : ∀ q, argRefs ([] ++ rxs) q ≤ u'.mine q := fun q => by
    have := rargs q
    rw [argRefs_cons_obj (by decide)] at this
    rw [hm]
    show argRefs rxs q ≤ rs.mine q - single 0x180 q
    omega
  have hdc := hd.callee ha hi
  have hlc := (RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl)
  obtain ⟨τ, htr⟩ := rTrace (E := E₀) (κ := u'.callee (argRefs ([] ++ rxs))) hΨ₁ hV hrd rfl (fun _ h => h) hmk hpend hdc hlc ht
  exact ⟨τ, htr, fun _ => ⟨rfl, _, .nil _, trivial⟩⟩

/-- **The application as one run of the caller's**
(`ApplyAuxI.nestRunS`): from `rs`, to `g` holding `v` at `-1`, the call
holding none of its arguments (`box 0` returned), its frame's tokens
its caller's, idle. -/
theorem rApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ thf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x180 :: rxs) q ≤ u₁.mine q) (OtherStep A [] tQ thf) c p rs u ∧
      u.g.V = V₄ ∧ u.g.rd = rd₄ ∧
      (∀ q, u.mine q + argRefs (0x180 :: rxs) q = rs.mine q + resultRefs (box 0) q) ∧
      u.hfTok = rs.hfTok ∧ u.g.CallIdle ∧ u.g.V.heap 0x100 = some (gO (-1) 0x80) := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP⟩ :=
    ApplyAuxI.nestRunS (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (rApplyS E) rs rfl rfl (rDom E) (rEnv E)
      rdisc rlaid rtoks (GState.callIdle_nil rfl) rargs
  exact ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP⟩

/-! ## Another thread's release of `w` after the exchange

The same application, with one other threads' step inside the code's
execution: after the exchange, the other thread holding `w` releases it
(`OtherStep.releaseLive`, `-2` to `-1`: the view `V₃`, the bytes `rd₃`),
so the call's drop of the old word, at `-1`, frees `w` (a `Deletion`);
then the drop of `g`. The end differs from the solo run's: `w` is gone. -/

/-- A step of another thread keeps the call's marking idle
(`OtherStep.callMarks`). -/
theorem callIdle_of_callMarks {g g' : GState}
    (h : g'.marks.filter (·.byCall) = g.marks.filter (·.byCall)) (hi : g.CallIdle) : g'.CallIdle := by
  intro r hr
  cases hb : r.byCall with
  | false => rfl
  | true =>
    have hm : r ∈ g'.marks.filter (·.byCall) := List.mem_filter.mpr ⟨hr, hb⟩
    rw [h] at hm
    have := hi r (List.mem_filter.mp hm).1
    rw [hb] at this; cases this

/-- Every object at a tracked count of a heap of the run is
allocator-backed and packable, at the run's blocks. -/
theorem rStorage {V : AllocView} {a b c d : Int} {x : Nat} {R : Nat → Prop}
    (hH : V.heap = rH a b c d x) (hB : V.blocks = rblocks) : DropStorage V R := fun _ _ o ho _ => by
  rw [hH] at ho
  rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨8, by rw [hB]; decide⟩, by unfold Packable; decide⟩
  · exact ⟨⟨8, by rw [hB]; decide⟩, by unfold Packable; decide⟩
  · exact ⟨⟨16, by rw [hB]; decide⟩, by unfold Packable; decide⟩
  · exact ⟨show (0x180, (fO 0).extent) ∈ V.blocks by rw [hB]; decide, by unfold Packable; decide⟩

/-- `RefSwapOK` of the exchange, from a state at `V₁` with no marking
record and no operation in flight, under a policy protecting nothing. -/
theorem rSwapOK {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = V₁) (hmk : κ.g.marks = [])
    (hpend : κ.g.pend = []) (o : Obj) (b : ObjBody) (ho : κ.g.V.heap 0x100 = some o)
    (hb : t₁.view.heap 0x100 = some (o.1, b)) :
    RefSwapOK Ψ tQ hf (fun y => b.refs.count y) κ.g 0x100 o b := by
  rw [hV, show V₁.heap 0x100 = some (gO (-2) 0x40) from rfl] at ho
  cases ho
  rw [show t₁.view.heap 0x100 = some (gO (-2) 0x80) from rfl] at hb
  cases hb
  refine ⟨⟨16, [0x40], rfl⟩, by decide, fun y z hy hr => ?_, fun P R hm a _ hP => ?_,
    fun _ op hop => by rw [hpend] at hop; cases hop⟩
  · rw [refs_g80] at hy
    obtain rfl := List.mem_singleton.mp (List.count_pos_iff.mp hy)
    obtain rfl := ownedReach_leaf (fun o ho => by
      rw [hV, show V₁.heap 0x80 = some (wO (-1)) from rfl] at ho
      cases ho; rfl) hr
    exact ⟨wO (-1), by rw [hV]; rfl, by decide, GState.not_marked_nil hmk _⟩
  · rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hP.elim
    · exact (hΨ P R hm a hP).elim

/-- The exchange's domain (`RefSwapDom`): on the atomic path, `g` at a
multi-threaded count, `RefSwapOK` (`rSwapOK`), a swap asking nothing of
get windows. -/
theorem rSwapDom {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = V₁) (hmk : κ.g.marks = [])
    (hpend : κ.g.pend = []) (auth : Nat → Nat) : RefSwapDom Ψ tQ hf auth κ .swap 0x100 t₁ :=
  fun o b ho hb => ⟨fun _ => ⟨rSwapOK hΨ hV hmk hpend o b ho hb, fun e => nomatch e⟩, fun h => by
    rw [hV, show V₁.heap 0x100 = some (gO (-2) 0x40) from rfl] at ho
    cases ho; exact absurd h (by decide)⟩

/-- `w` freed: the heap after the call's drop of it at `-1`. -/
def H₅ : LeanHeap := fun c => if c = 0x40 then none else V₃.heap c

def V₅ : AllocView := { V₃ with heap := H₅, blocks := V₃.blocks.filter fun b => b.1 ∉ [0x40] }

/-- After the code's drop of `g` (`-1`), `w` freed. -/
def V₆ : AllocView := { V₅ with heap := V₅.heap.setRc 0x100 (-1) }

def rd₆ : ByteReader := writeBytes rd₃ 0x100 (rcBytes (-1))

theorem H₅_some {c : Nat} {o : Obj} (h : H₅ c = some o) :
    (c = 0x80 ∧ o = wO (-1)) ∨ (c = 0x100 ∧ o = gO (-2) 0x80) ∨ (c = 0x180 ∧ o = fO (-1)) := by
  unfold H₅ at h
  split at h
  · cases h
  · next hc =>
    rw [V₃_heap] at h
    rcases rH_some h with ⟨e, -⟩ | h' | h' | h'
    · exact absurd e hc
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')

/-- The other thread's release of `w`, `-2` to `-1`. -/
theorem relw : DecRefLive 0x40 V₂ rd₂ (.ok (V₃, rd₃)) :=
  ⟨wO (-2), -1, rfl, by decide, wO (-2), rfl, rfl,
    fun x hx => writeBytes_writesOnly rd₂ 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

/-- `w`'s deletion at `-1`: nothing else changes (`w` has no field). -/
theorem delw : Deletion V₃.heap 0x40 [0x40] H₅ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wO (-1), rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    have hc' := hc
    rw [V₃_heap] at hc'
    rcases rH_some hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨-1, by decide, by decide⟩
    · exact ⟨-2, by decide, by decide⟩
    · exact ⟨-1, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else V₃.heap c) = none
    split
    · rfl
    · exact hc

/-- The call's drop of `w` at `-1` frees it. -/
theorem decw : DecRef 0x40 V₃ rd₃ (.ok (V₅, rd₃)) :=
  ⟨wO (-1), rfl, by
    rw [show decRef (wO (-1)).1.rc = none by decide]
    refine ⟨[0x40], H₅, delw, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    rcases H₅_some hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [V₃_heap] at hc; cases hc; exact absurd rfl hne⟩

theorem dec100e : DecRef 0x100 V₅ rd₃ (.ok (V₆, rd₆)) :=
  ⟨gO (-2) 0x80, rfl, by
    rw [show decRef (gO (-2) 0x80).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨gO (-2) 0x80, rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₃ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem taskFree₅ : TaskFree V₅.heap 0x100 := fun _ _ o ho _ => by
  rcases H₅_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

/-- After the call's drop of `w`, freed. -/
def t₂e : CallState := ⟨V₅, rd₃, fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After the code's drop of `g`: the call holds nothing. -/
def t₃e : CallState := ⟨V₆, rd₆, fun q => t₂e.held q - if q = 0x100 then 1 else 0, [], []⟩

/-- The code's events: the mark, the exchange, the other thread's
release of `w`, the two drops. -/
def rEventsE : List CallEvent :=
  [.mark 0x80 [] V₁ rd₁, .refSwap .swap 0x100 t₁, .env V₃ rd₃, .own t₂e, .own t₃e]

def rIoE : ICallObs := ⟨rEventsE, none⟩

/-- `fun g v => g.set v` with the other thread's release of `w` inside
it: the same code, its sequential execution `refSetSpec`'s (`rIo`), its
executions among other threads that one and `rIoE`. -/
def refSetSpecE : CodeSpec where
  Pre _ _ _ := True
  Exec := refSetSpec.Exec
  ExecI xs V rd io out := refSetSpec.Exec xs V rd io out ∨
    (xs = rxs ∧ V = V₁ ∧ rd = rd₁ ∧ io = rIoE ∧ out = .ok (box 0, V₆, rd₆))

/-- **The execution with the other thread's release is a run of the
contract from the entry**: the release an `env` event at `V₃`, the
call's drop of `w` then a deletion. -/
theorem rRunE {E : RuntimeEnv A} :
    IRun E (fun _ => False) (CallState.entry rxs V₁ rd₁) rEventsE t₃e :=
  .mark (.inr (show 0 < argRefs rxs 0x80 by decide)) (by decide) markPre (fun _ => ⟨rfl, rfl⟩) markRet
    (.refSwap swapEffect
      (.env (.own (.drop (show 0 < t₁.held 0x40 by decide) (taskFree_of V₃_heap) decw)
        (.own (.drop (show 0 < t₂e.held 0x100 by decide) taskFree₅ dec100e) (.nil _)))))

/-- **The code is legal among other threads** (`CodeSpec.LegalI`): its
sequential execution is `refSetSpec`'s (`rLegal`), one among other
threads; each of these ends as `ICallPost` asks, asking for no storage. -/
theorem rLegalE (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    refSetSpecE.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨.inl hx, ((rLegal E xs V rd).1 io out hx).2⟩, fun io out hx => ?_⟩
  rcases hx with hx | hx
  · exact (rLegal E xs V rd).2 io out hx
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, t₃e, rRunE, rfl, rfl, t₃_held, rfl, rfl⟩, by decide⟩

/-- **What the lift asks of the execution with the other thread's
release** (`ILifts`, through `IRun.iLifts`), under `rLifts`' premises:
as there up to the exchange; then, for every other threads' step from
the state the exchange leaves to a state at `V₃` and `rd₃` (the release
among them), the lift's conditions there from the discipline there,
and the end `K` at every state whose view is the drops' (`V₆`), the
call's marking idle as the other threads' step leaves it
(`OtherStep.callMarks`). -/
theorem rLiftsE {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {K : RunState → Prop}
    (hK : ∀ τ : RunState, τ.g.V = V₆ → K τ) (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILifts A Ψ tQ tQ hf (fun _ => False) (fun τ _ => τ.g.CallIdle ∧ K τ) κ
      (CallState.entry rxs κ.g.V κ.g.rd) rEventsE := by
  rw [hV, hrd]
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (rRunE (E := E)).iLifts (Ψ := Ψ) (fun _ h => h) hA hd hl ht (fun _ => GState.callIdle_nil hmk)
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h) ⟨.inr fun _ _ _ _ h => h, ?_⟩
  intro τ hS _ _ _ _ _ _
  obtain rfl := rSeg_fast hV hmk hS
  refine ⟨fun _ _ h => (by cases h), ?_⟩
  dsimp only [IRestartsP]
  refine ⟨fun h => h, fun _ h => h.elim, rSwapDom hΨ hV hmk hpend _,
    fun _ _ _ _ => ⟨fun _ _ h => (by cases h), fun c p σ' hO hV' _ hd' _ _ hA' => ⟨fun _ _ _ =>
      ⟨hd'.callReads_of_at hA' (fun _ h => h.elim), rStorage V₃_heap rfl,
        fun _ h => h.elim, fun _ _ h => h.elim, fun c o ho => ?_⟩,
      fun _ _ _ _ _ _ _ _ _ _ => ⟨callIdle_of_callMarks hO.callMarks (GState.callIdle_nil hmk), hK _ rfl⟩⟩⟩⟩
  rw [show (t₁.withView V₃ rd₃).view.heap = V₃.heap from rfl, V₃_heap] at ho
  rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

/-- **The other thread's release realized** (`IEnvSteps`): at the state
the exchange leaves, the release of `w` is a step of theirs
(`OtherStep.releaseLive`) when another thread holds `w` there (`hw`). -/
theorem rEnvStepsE {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = V₁)
    (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hw : hf 0x40 + κ.g.L.count (InFlight.incPending 0x40) < κ.g.held 0x40) :
    IEnvSteps A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEventsE := by
  rw [hV, hrd]
  refine ⟨κ, ⟨GState.callIdle_nil hmk, GState.callIdle_nil hmk,
      .inl ⟨.inr ⟨wO (-1), by rw [hV]; rfl, by decide⟩, by decide, rfl, rfl⟩⟩, hV, hrd,
    fun _ _ _ hd₁ hl₁ ht₁ => ?_⟩
  have h40 : t₁.held 0x40 = 1 := by decide
  have hm40 : κ.mine 0x40 = 0 := by rw [hm]; decide
  refine ⟨_, _, _, OtherStep.releaseLive (Ψ := Ψ) hd₁ hl₁ ht₁ (a := 0x40) (o := wO (-2)) (rc' := -1)
    ?_ (GState.not_reserved_nil hmk _) rfl (by decide) (by decide) (.inl ?_) relw, rfl, rfl,
    by intros; simp only [IEnvStepsP]; intros; trivial⟩
  · show t₁.held 0x40 + hf 0x40 + (κ.liftIn [] t₁ κ.g.raw κ.g.resv).g.markHeld 0x40 +
      (κ.liftIn [] t₁ κ.g.raw κ.g.resv).g.pendHeld 0x40 + (κ.g.L ++ []).count (InFlight.incPending 0x40) <
      κ.g.held 0x40 - κ.mine 0x40 + t₁.held 0x40
    rw [GState.markHeld_nil (show (κ.liftIn [] t₁ κ.g.raw κ.g.resv).g.marks = [] from hmk),
      GState.pendHeld_nil (show (κ.liftIn [] t₁ κ.g.raw κ.g.resv).g.pend = [] from hpend),
      List.append_nil, h40, hm40]
    omega
  · show 0 < t₁.held 0x40 + hf 0x40
    rw [h40]; omega

/-- **The lifted run of the execution with the other thread's release**
(`ILifts.trace`), under `rLifts`' premises and another thread holding
`w` (`hw`). -/
theorem rTraceE {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hw : hf 0x40 + κ.g.L.count (InFlight.incPending 0x40) < κ.g.held 0x40)
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ τ, ILiftTrace A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEventsE τ := by
  have hA : κ.At (CallState.entry rxs κ.g.V κ.g.rd) :=
    ⟨rfl, rfl, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hI := rLiftsE (E := E) (K := fun _ => True) (fun _ _ => trivial) hΨ hV hrd hm hmt hmk hpend hd hl ht
  have hR : IRun E (fun _ => False) (CallState.entry rxs κ.g.V κ.g.rd) rEventsE t₃e := by
    rw [hV, hrd]; exact rRunE
  exact ILifts.trace (fun _ h => h) (fun _ h => h.elim) hR hI (rEnvStepsE hV hrd hm hmk hpend hw) hA hd hl ht

/-! ### The application with the other thread's release -/

def rSpecsE : CodeSpecs := fun fn => if fn = 0x5000 then some refSetSpecE else none

def rObsE : ApplyObsI ApplyPhaseLog :=
  .exact ⟨[], rlog, (V₁, rd₁)⟩ ⟨0x5000, 2, []⟩ [] rIoE (box 0) (V₆, rd₆) []

theorem rExecIE : refSetSpecE.ExecI ([] ++ rxs) V₁ rd₁ rIoE (.ok (box 0, V₆, rd₆)) :=
  .inr ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`lean_apply_2(f, g, v)` with the other thread's release of `w`
inside the code**: `box 0` returned, `g` holding `v`, `w` freed. -/
theorem rApplySE (E : RuntimeEnv A) :
    ApplyAuxI rSpecsE (ApplyPhaseS A E) 1 0x180 rxs (V₀, rd₀) rObsE (.ok (box 0, V₆, rd₆)) :=
  .exact (hdr := (fO (-2)).1) (by decide) rfl (by decide)
    ⟨[.dec 0x180], (V₁, rd₁), rProg, rfl, by simp [rlog], .cons decf (.nil _), fun _ _ _ h => by cases h⟩
    ⟨refSetSpecE, rfl, trivial, rExecIE⟩

/-- The continuation: `g` holds `v`, at `-1`. `ApplyDomS` asks it at the
end of every execution among other threads (`ExecI`), and the code's
sequential execution `rIo` is one of them (`CodeSpec.LegalI` asks
`Exec ⊆ ExecI`), so the solo end `V₄`, where `w` stays live at `-1`, is
reached through `ExecI` too: the continuation does not say `w` is freed.
That is the end's view (`V₆`, by `rfl`, in `rApplySE_run`). -/
def rPE : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x100 = some (gO (-1) 0x80)

theorem rDomE (E : RuntimeEnv A) :
    ApplyDomS A [] tQ tQ thf rSpecsE E (fun _ es => es = []) rBi rPE 1 rs 0x180 rxs := by
  intro es s hB htr _
  subst hB; cases htr
  rw [iteF (show ¬ IsScalar 0x180 by decide)]
  intro hdr fn ar fixed ho
  rw [show rs.g.V.heap 0x180 = some (fO (-2)) from rfl] at ho
  cases ho
  simp only [show applyCase ([] : List Nat).length 2 rxs.length = .exact by decide]
  intro ps hps
  obtain rfl := Option.some.inj (rProg.symm.trans hps)
  intro g e hg htr _ t _
  simp only at hg
  subst hg; cases htr
  refine ⟨⟨fun c hc => absurd hc (no_exhaust (o := fO (-2)) rfl (by decide) c), fun _ _ hx => hx.elim⟩,
    fun u' hpost _ _ spec hS es e' hB htr' => ?_⟩
  subst hB; cases htr'
  simp only [rSpecsE, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  obtain ⟨L₂, -, rfl⟩ := hpost
  intro hd hl ht _ _ _ _ hmt _
  refine ⟨rLegalE E _ _ _, fun io g V₂ rd₂ hx => ?_⟩
  rcases hx with ⟨-, hV, hrd, rfl, -⟩ | ⟨-, hV, hrd, rfl, -⟩
  · exact rLifts (E := E) (fun τ hτ es u hB htr => by
        subst hB; cases htr
        show τ.g.V.heap 0x100 = some (gO (-1) 0x80)
        rw [hτ]; rfl)
      hΨ₁ hV hrd rfl hmt rfl rfl hd hl ht
  · exact rLiftsE (E := E) (fun τ hτ es u hB htr => by
        subst hB; cases htr
        show τ.g.V.heap 0x100 = some (gO (-1) 0x80)
        rw [hτ]; rfl)
      hΨ₁ hV hrd rfl hmt rfl rfl hd hl ht

/-- **The transcript realized**: no other threads' step at the
boundaries or in the phase; inside the code the other thread's release
of `w`, a step of theirs at the state the exchange leaves (`rTraceE`:
another thread holds `w` there, the release of `f` having recorded no
pending increment of it). -/
theorem rEnvE (E₀ : RuntimeEnv A) :
    ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) rBi rs 0x180 rxs rObsE := by
  refine ⟨rfl, rs, .nil _, fun _ _ ps hps => ?_⟩
  obtain ⟨rfl⟩ := Option.some.inj (rProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost _ => ?_⟩
  obtain ⟨L₂, hL₂, hu⟩ := hpost
  have hK : L₂.count (InFlight.incPending 0x40) = 0 := by
    rw [List.count_eq_zero]
    intro hx
    rcases hL₂ with ⟨o, o', -, -, rfl⟩ | ⟨F, -, hs, -⟩
    · split at hx <;> simp at hx
    · obtain ⟨c, hc⟩ := hs _ hx
      cases hc
  have hV : u'.g.V = V₁ := by rw [hu]
  have hrd : u'.g.rd = rd₁ := by rw [hu]
  have hmk : u'.g.marks = [] := by rw [hu]; rfl
  have hpend : u'.g.pend = [] := by rw [hu]; rfl
  have hm : u'.mine = fun q => rs.mine q - single 0x180 q := by rw [hu]
  have hheld : u'.g.held 0x40 = 1 := by rw [hu]; rfl
  have hL : u'.g.L = [] ++ L₂ := by rw [hu]; rfl
  refine ⟨rfl, _, .nil _, fun ⟨hd, hl, ht, hi⟩ => ?_⟩
  have ha : ∀ q, argRefs ([] ++ rxs) q ≤ u'.mine q := fun q => by
    have := rargs q
    rw [argRefs_cons_obj (by decide)] at this
    rw [hm]
    show argRefs rxs q ≤ rs.mine q - single 0x180 q
    omega
  have hdc := hd.callee ha hi
  have hlc := (RunState.Laid.resume_iff _).mp (by rw [RunState.resume_callee ha]; exact hl)
  have hw : u'.calleeHf thf (argRefs ([] ++ rxs)) 0x40 +
      (u'.callee (argRefs ([] ++ rxs))).g.L.count (InFlight.incPending 0x40) <
      (u'.callee (argRefs ([] ++ rxs))).g.held 0x40 := by
    show thf 0x40 + (u'.mine 0x40 - argRefs rxs 0x40) + u'.g.L.count (InFlight.incPending 0x40) < u'.g.held 0x40
    rw [hm, hL, List.nil_append, hK, hheld]
    decide
  obtain ⟨τ, htr⟩ := rTraceE (E := E₀) (κ := u'.callee (argRefs ([] ++ rxs))) hΨ₁ hV hrd rfl
    (fun _ h => h) hmk hpend hw hdc hlc ht
  exact ⟨τ, htr, fun _ => ⟨rfl, _, .nil _, trivial⟩⟩

/-- **The application with the other thread's release as one run of the
caller's** (`ApplyAuxI.nestRunS`): from `rs`, to `g` holding `v` at `-1`
and `w` freed, the call holding none of its arguments, its frame's
tokens its caller's, idle. The statement exposes only the run's
endpoints; the code-level order of the events (the release between the
exchange and the drop) is what the composed trace carries (`rTraceE`). -/
theorem rApplySE_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ thf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x180 :: rxs) q ≤ u₁.mine q) (OtherStep A [] tQ thf) c p rs u ∧
      u.g.V = V₆ ∧ u.g.rd = rd₆ ∧
      (∀ q, u.mine q + argRefs (0x180 :: rxs) q = rs.mine q + resultRefs (box 0) q) ∧
      u.hfTok = rs.hfTok ∧ u.g.CallIdle ∧ u.g.V.heap 0x100 = some (gO (-1) 0x80) ∧
      u.g.V.heap 0x40 = none := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP⟩ :=
    ApplyAuxI.nestRunS (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (rApplySE E) rs rfl rfl (rDomE E)
      (rEnvE E) rdisc rlaid rtoks (GState.callIdle_nil rfl) rargs
  exact ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP, by rw [hV]; rfl⟩

end LeanObjectModelTests.ApplyRefSet
