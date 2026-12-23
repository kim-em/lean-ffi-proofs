/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyRefSet

/-!
# `Ref.set` through `lean_apply_2` with a walking mark (`ApplyRefSetWalk.lean`)

Milestone 5, item A3d-4W-b: the walking mark at the application level.
`ApplyRefSet.lean`'s `lean_apply_2(f, g, v)`, the code `Ref.set g v`,
with `v` unshared (count `1`, no field): `Ref.set` on the
multi-threaded `g` first marks `v` (`lean_mark_mt`, an `IRun.mark` with
no fast path, `notFast`), and the mark's walk is one iteration, marking
`v` to `markMtRc 1 = -1` (`vWalk`, `MarkRet`); then the exchange of
`w` for `v` and the drops. The lift asks `RefSwapOK` at **every** end
`τ` of the mark's segment at the event's view and bytes (`Vm`, `rdm`)
that satisfies the discipline, the layout and the tokens, other
threads' steps possibly inside the segment, not only at the end the
realization builds (`MarkSegment.solo`, `v` private: the walk alone, in
both witnesses). At each such `τ` the new word `v` is shared (its count
`-1` in `Vm`) and unmarked (`DisciplineP.callAccessible_unmarked`, `τ`
idle); the lender-slot
clause (no operation in flight borrowing through `g`'s slot) is
discharged two ways, one witness each:

- (a) `Shared`: another thread holds `g`, so `g` is reached by the
  other threads; the clause comes from the discipline at `τ`
  (`Discipline.refSwap_notLender`, REFSWAP-PENDWALK). `w` stays live.
- (b) `Private`: only the call and its caller's frame hold `g`, and `w`
  only through `g`'s field; the clause comes from the segment
  (`MarkSegmentP.pendOff`: `g` beyond the other threads' and the
  deletions' reach at the segment's start stays so, on no operation's
  lender at its end), deliberately, as the non-vacuity witness for
  A3d-4W-a's private-segment lemmas. The call's drop of `w` then frees
  it (a `Deletion`).

Each witness ends in the application as one run of the caller's
(`ApplyAuxI.nestRunS`, `rApplyS_run`). As in `ApplyRefSet.lean`, these
are model fixtures of the composition, not scheduling tests, and each
`ExecI` is a hand-written transcript: that it is what compiled
`Ref.set` code emits, its drop order included, is the separate
projection obligation (`Closure.lean`, `CodeSpec`). Each fixture's
sequential execution is that execution (REFST-SETTEST): observed as one
with its walking mark and its exchange (`ICallObs.SeqX`, `rSeqX`), the
mark's whole-view result as `lean_mark_mt` returns alone
(`MarkMtResult`, `markMtRetW`), so `CodeSpec.LegalI`'s sequential clause
holds of it, not vacuously.
-/

namespace LeanObjectModelTests.ApplyRefSetWalk

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release LeanObjectModelTests.ApplyI LeanObjectModelTests.ApplyS
open LeanObjectModelTests.ApplyRefSet

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Shared facts: the walk of `v` -/

theorem rH_setRc80 (a b c d : Int) (x : Nat) (b' : Int) :
    (rH a b c d x).setRc 0x80 b' = rH a b' c d x := by
  funext y
  unfold LeanHeap.setRc
  split
  · next h => subst h; rfl
  · next h =>
    have b2 : (y == 0x80) = false := beq_false_of_ne h
    simp [rH, ApplyRefSet.rl, LeanHeap.ofList, List.lookup, b2]

/-- A one-object mark: the heap's counts of `[x]` written is its count
at `x` set. -/
theorem markRc_single {H : LeanHeap} {x : Nat} {o : Obj} (ho : H x = some o) (f : Int → Int) :
    H.markRc [x] f = H.setRc x (f o.1.rc) := by
  funext y
  unfold LeanHeap.markRc LeanHeap.setRc
  by_cases h : y = x
  · subst h; simp [ho]
  · simp [h]

/-- Bytes agreeing with `rd` but on the four at `a`, which hold `bs`,
are `rd` with `bs` written there. -/
theorem eq_writeBytes {rd rd' : ByteReader} {a : Nat} {bs : List UInt8} (hl : bs.length = 4)
    (h1 : ∀ x, (x < a ∨ a + 4 ≤ x) → rd' x = rd x) (h2 : BytesAt rd' a bs) :
    rd' = writeBytes rd a bs := funext fun x => by
  unfold writeBytes
  split
  · rename_i hx
    have := h2 (x - a) (by omega)
    rw [show a + (x - a) = x by omega] at this
    rw [this, List.getElem?_eq_getElem (by omega)]
  · exact h1 x (by omega)

theorem rcBytes_length (rc : Int) : (rcBytes rc).length = 4 := by
  simp [rcBytes, leBytes_length]

theorem markMtRc_one : markMtRc 1 = -1 := by decide

/-- In a heap of the run with `g` holding `w`, no object has an edge to
`v` or to `g`: what owning edges reach of either is a root. -/
theorem reach_root {H : LeanHeap} {a b c d : Int} {L : List InFlight} {P roots : Nat → Prop} {y : Nat}
    (hy : y = 0x80 ∨ y = 0x100) (hH : H = rH a b c d 0x40) (h : OwnedReach H L P roots y) : roots y := by
  subst hH
  cases h with
  | root h => exact h
  | @edge z _ o _ hz hlt _ =>
    have hpos : 0 < o.2.refs.count y := by omega
    rcases hy with rfl | rfl <;>
    rcases rH_some hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      (simp only [wO, gO, fO, List.count_pos_iff] at hpos; exact absurd hpos (by decide))

/-- The walk of the unshared `v` (no field): one iteration, which marks
it, and an empty worklist. -/
def vWalk (H : LeanHeap) : MarkWalk :=
  { MarkWalk.start H 0x80 with heap := H.setRc 0x80 (markMtRc 1), todo := [], done := [0x80] }

theorem vWalk_run {H : LeanHeap} (ho : H 0x80 = some (wO 1)) :
    MarkRun isUnshared markMtRc (.start H 0x80) (vWalk H) :=
  .step (.mark (x := 0x80) (rest := []) rfl (by decide) ho (by decide)) (.refl _)

/-- `v`'s `MarkSet`: itself (it has no field). -/
theorem vMarkSet {H : LeanHeap} (ho : H 0x80 = some (wO 1)) : MarkSet isUnshared H 0x80 [0x80] where
  nodup := by decide
  sound c hc := by
    obtain rfl := List.mem_singleton.mp hc
    exact .root ho (by decide)
  root _ _ _ := List.mem_singleton_self _
  closed c hc o ho' b hb := by
    obtain rfl := List.mem_singleton.mp hc
    rw [ho] at ho'; cases ho'
    rw [show (wO 1).2.refs = [] by decide] at hb; cases hb

/-- `lean_mark_mt(v)`'s domain on a heap of the run: `v` live, and no
object of the heap external. -/
theorem vMarkPre {V : AllocView} {a c d : Int} {x : Nat} (hH : V.heap = rH a 1 c d x) :
    MarkMtPre 0x80 V := by
  refine ⟨.inr (by rw [hH]; rfl), fun M _ c' _ o ho sz fs => ?_⟩
  rw [hH] at ho
  rcases rH_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro e <;> cases e

/-- **`v`'s `MarkSet` is private at a callee state** at the entry's view
with no marking record, no operation in flight and nothing being
deleted, the threads holding of `v` only the call's reference: no
object has an edge to `v` (`reach_root`), so what reaches it is a
root, and none is. -/
theorem vPrivate {hf : Nat → Nat} {κ : RunState} {a c d : Int} (hH : κ.g.V.heap = rH a 1 c d 0x40)
    (hm : κ.mine 0x80 = 1) (hheld : κ.g.held 0x80 = 1) (hpend : κ.g.pend = []) (hD : κ.g.D = []) :
    (∀ x ∈ [0x80], ¬ OtherAccessible hf κ x) ∧ (∀ x ∈ [0x80], ¬ DelAccess κ x) ∧
      ∀ x ∈ [0x80], ¬ κ.g.PendReach x := by
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_⟩ <;> obtain rfl := List.mem_singleton.mp hx
  · rcases reach_root (.inl rfl) hH h with h | ⟨⟨o, ho, h0⟩, -⟩
    · rw [hm, hheld] at h; omega
    · rw [hH, show rH a 1 c d 0x40 0x80 = some (wO 1) from rfl] at ho
      cases ho; exact absurd h0 (by decide)
  · have h' : 0x80 ∈ κ.g.D := reach_root (.inl rfl) hH h
    rw [hD] at h'; cases h'
  · rcases reach_root (.inl rfl) hH h with h | h | ⟨op, hop, -⟩
    · rw [GState.pendHeld_nil hpend] at h; exact absurd h (Nat.lt_irrefl 0)
    · rw [GState.pendAcq_nil hpend] at h; exact absurd h (Nat.lt_irrefl 0)
    · rw [hpend] at hop; cases hop

/-! ## (a) A ref another thread holds -/

namespace Shared

/-- At the application's start: `w` at `-2` (`g`'s edge and another
thread's reference), `v` unshared at `1` (the call's), `g` at `-2` (the
call's and another thread's), `f` at `-2` (the call's and another
thread's). -/
def V₀ : AllocView := ⟨rH (-2) 1 (-2) (-2) 0x40, [], rblocks⟩

def rd₀ : ByteReader := readerOf (ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40)

/-- After the release's `lean_dec_ref(f)`: the code's entry. -/
def V₁ : AllocView := { V₀ with heap := V₀.heap.setRc 0x180 (-1) }

def rd₁ : ByteReader := writeBytes rd₀ 0x180 (rcBytes (-1))

/-- After the mark of `v`: its count `markMtRc 1 = -1`. -/
def Vm : AllocView := { V₁ with heap := V₁.heap.markRc [0x80] markMtRc }

def rdm : ByteReader := writeBytes rd₁ 0x80 (rcBytes (markMtRc 1))

/-- After the exchange: `g` holds `v`. -/
def V₂ : AllocView := { Vm with heap := Vm.heap.set 0x100 (gO (-2) 0x80) }

def rd₂ : ByteReader := writeBytes rdm 0x100 (gO (-2) 0x80).encode

/-- After `Ref.set`'s drop of `w` (`-1`). -/
def V₃ : AllocView := { V₂ with heap := V₂.heap.setRc 0x40 (-1) }

def rd₃ : ByteReader := writeBytes rd₂ 0x40 (rcBytes (-1))

/-- After the code's drop of `g` (`-1`). -/
def V₄ : AllocView := { V₃ with heap := V₃.heap.setRc 0x100 (-1) }

def rd₄ : ByteReader := writeBytes rd₃ 0x100 (rcBytes (-1))

theorem V₁_heap : V₁.heap = rH (-2) 1 (-2) (-1) 0x40 := rH_setRc180 _ _ _ _ _ _

theorem Vm_eq : Vm.heap = V₁.heap.setRc 0x80 (markMtRc 1) :=
  markRc_single (H := V₁.heap) (x := 0x80) (o := wO 1) rfl markMtRc

theorem Vm_heap : Vm.heap = rH (-2) (-1) (-2) (-1) 0x40 := by
  rw [Vm_eq, V₁_heap, markMtRc_one, rH_setRc80]

theorem V₂_heap : V₂.heap = rH (-2) (-1) (-2) (-1) 0x80 := by
  show Vm.heap.set 0x100 (gO (-2) 0x80) = _
  rw [Vm_heap, rH_set100]

theorem V₃_heap : V₃.heap = rH (-1) (-1) (-2) (-1) 0x80 := by
  show V₂.heap.setRc 0x40 (-1) = _
  rw [V₂_heap, rH_setRc40]

theorem V₄_heap : V₄.heap = rH (-1) (-1) (-1) (-1) 0x80 := by
  show V₃.heap.setRc 0x100 (-1) = _
  rw [V₃_heap, rH_setRc100]

/-! ### The caller's state -/

/-- The call holds `f`, `g` and `v`; another thread `w`, `g` and `f`
(`ApplyRefSet`'s references, `v` now unshared). -/
def rs : RunState :=
  ⟨⟨V₀, rd₀, heldOf rheldL, [], [], [], [], [], [], []⟩, heldOf rmineL, fun _ => False, fun _ => False⟩

theorem rwf : V₀.WF A rd₀ := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList (ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40) b.1).any
        fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

theorem rle (q : Nat) : rs.mine q + thf q ≤ rs.g.held q := ApplyRefSet.rle q

theorem rdisc : Discipline tQ thf rs where
  inv := show GlobalInv V₀ (heldOf rheldL) [] [] from
    ⟨globalCount_of_check (l := ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_ofList (ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40)
  markHeld_le := RunState.markHeld_le_of_nil rfl rle
  committed := RunState.committed_of_nil rfl rle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (ApplyRefSet.rl (-2) 1 (-2) (-2) 0x40)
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

/-! ### The code's execution among other threads -/

/-- After the exchange: the call holds `w`, `g` holds `v` (`ApplyRefSet`'s
references). -/
def t₁ : CallState := ⟨V₂, rd₂, ApplyRefSet.t₁.held, [], []⟩

def t₂ : CallState := ⟨V₃, rd₃, ApplyRefSet.t₂.held, [], []⟩

def t₃ : CallState := ⟨V₄, rd₄, ApplyRefSet.t₃.held, [], []⟩

/-- The code's events: the walking mark of `v`, the exchange, the two
drops. -/
def rEvents : List CallEvent := [.mark 0x80 [] Vm rdm, .refSwap .swap 0x100 t₁, .own t₂, .own t₃]

def rIo : ICallObs := ⟨rEvents, none⟩

/-- **`fun g v => g.set v` among other threads, `v` unshared**: the one
execution `rIo` from the entry at `V₁` and `rd₁`, returning `box 0`,
sequential (the walking mark as `lean_mark_mt` returns alone, the
exchange the call's own, `ICallObs.SeqX`, `rSeqX`) and so among other
threads. -/
def refSetSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = rxs ∧ V = V₁ ∧ rd = rd₁ ∧ io = rIo ∧ out = .ok (box 0, V₄, rd₄)

/-- `v` is unshared: the mark is no fast path. -/
theorem notFast (h : IsScalar 0x80 ∨ ∃ o, V₁.heap 0x80 = some o ∧ isUnshared o.1.rc = false) : False := by
  rcases h with h | ⟨o, ho, hu⟩
  · exact absurd h (by decide)
  · rw [show V₁.heap 0x80 = some (wO 1) from rfl] at ho
    cases ho; exact absurd hu (by decide)

/-- **The mark's walk returns as the contract says** (`MarkRet`): one
iteration marking `v`, its count word written. -/
theorem markRetW : MarkRet V₁.heap rd₁ 0x80 [] Vm.heap rdm := by
  refine ⟨vWalk V₁.heap, vWalk_run rfl, rfl, rfl, fun c hc => ?_, fun c hc o ho => ?_,
    fun c hc o ho y h1 h2 => ?_⟩
  · rw [Vm_eq]; rfl
  · obtain rfl := List.mem_singleton.mp hc
    rw [show V₁.heap 0x80 = some (wO 1) from rfl] at ho
    cases ho; exact writeBytes_bytesAt _ _ _
  · obtain rfl := List.mem_singleton.mp hc
    unfold rdm writeBytes
    rw [rcBytes_length]
    split
    · omega
    · rfl

theorem swapWrites : WritesOnly rdm rd₂ 0x100 (gO (-2) 0x40).extent := fun x hx =>
  writeBytes_writesOnly rdm 0x100 _ x (by
    have : (gO (-2) 0x80).encode.length = 16 := by decide
    have : (gO (-2) 0x40).extent = 16 := by decide
    omega)

/-- **`Ref.set g v` on the multi-threaded `g`, after the walk**: the
exchange of `w` for `v`, `v` now shared. -/
theorem swapEffect : RefSwapEffect A (fun _ => False) .swap (CallState.entry rxs Vm rdm) 0x100 t₁ :=
  ⟨gO (-2) 0x40, 16, 0x40, 0x80, rd₂, .root (.inl (show 0 < argRefs rxs 0x100 by decide)),
    show Vm.heap 0x100 = _ by rw [Vm_heap]; rfl, rfl,
    ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inr ⟨wO (-1), show Vm.heap 0x80 = _ by rw [Vm_heap]; rfl, by decide⟩)⟩,
    fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ argRefs rxs q
      rw [refs_g80]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [Ne.symm h],
    swapWrites, by decide, rfl⟩

theorem dec40 : DecRef 0x40 V₂ rd₂ (.ok (V₃, rd₃)) :=
  ⟨wO (-2), by rw [V₂_heap]; rfl, by
    rw [show decRef (wO (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨wO (-2), by rw [V₂_heap]; rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₂ 0x40 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem dec100 : DecRef 0x100 V₃ rd₃ (.ok (V₄, rd₄)) :=
  ⟨gO (-2) 0x80, by rw [V₃_heap]; rfl, by
    rw [show decRef (gO (-2) 0x80).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨gO (-2) 0x80, by rw [V₃_heap]; rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₃ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

/-- **The execution is a run of the contract from the entry** (`IRun`):
the walking mark, the exchange, the two drops. -/
theorem rRun {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry rxs V₁ rd₁) rEvents t₃ :=
  .mark (.inr (show 0 < argRefs rxs 0x80 by decide)) (by decide) (vMarkPre V₁_heap)
    (fun h => (notFast h).elim) markRetW
    (.refSwap swapEffect
      (.own (.drop (show 0 < ApplyRefSet.t₁.held 0x40 by decide) (ApplyRefSet.taskFree_of V₂_heap) dec40)
        (.own (.drop (show 0 < ApplyRefSet.t₂.held 0x100 by decide) (ApplyRefSet.taskFree_of V₃_heap) dec100)
          (.nil _))))

/-- **The walking mark's whole-view result** (`MarkMtResult`, what
`CallEvent.SeqX` asks of a mark event): `v`, unshared with no field,
the one object marked (`MarkSet`), its count word written to
`markMtRc 1` (`MarkWrites`), as `lean_mark_mt` returns alone. -/
theorem markMtRetW : MarkMtResult 0x80 V₁ rd₁ (.ret Vm rdm) := by
  have hv : V₁.heap 0x80 = some (wO 1) := rfl
  have hr : (wO 1).2.refs = [] := by decide
  refine ⟨[0x80], ⟨by decide, fun c hc => ?_, fun _ _ _ => List.mem_singleton_self _,
    fun c hc o ho b hb => ?_⟩, rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact .root hv (by decide)
  · obtain rfl := List.mem_singleton.mp hc
    rw [hv] at ho; cases ho; rw [hr] at hb; cases hb
  · exact writeBytes_writesOnly rd₁ 0x80 _ x (by
      rw [rcBytes_length]; exact hx 0x80 (List.mem_singleton_self _))
  · obtain rfl := List.mem_singleton.mp hc
    rw [hv] at ho; cases ho; exact writeBytes_bytesAt _ _ _

/-- **The execution is a sequential one, its exchange admitted**
(`ICallObs.SeqX`): the walking mark returns as `lean_mark_mt` does alone
(`markMtRetW`), then the exchange and the two drops, the call's own; no
end. -/
theorem rSeqX : rIo.SeqX (CallState.entry rxs V₁ rd₁) :=
  ⟨⟨markMtRetW, trivial⟩, fun _ h => nomatch h⟩

/-- **The code is legal among other threads** (`CodeSpec.LegalI`): its
one execution is sequential with its mark and exchange (`rSeqX`), and
ends as `ICallPost` asks, asking for no storage. -/
theorem rLegal (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    refSetSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact rSeqX
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, t₃, rRun, rfl, rfl, ApplyRefSet.t₃_held, rfl, rfl⟩, by decide⟩

/-! ### What the lift asks of it -/

/-- **What the lift asks of the execution with the walking mark**
(`ILifts`, through `IRun.iLifts`), from every callee state of the
discipline, laid out, with well-formed tokens, at the entry's view and
bytes, holding exactly the arguments and no token, with no marking
record, under a policy whose levels protect nothing: at **every** end
`τ` of a segment of the mark (other threads' steps possibly inside it)
at the event's view and bytes, of the discipline, laid out, with
well-formed tokens and at the event's call state (`τ.At`), the
exchange's `RefSwapOK` at `τ`: `v` shared at the event's view and
unmarked (`DisciplineP.callAccessible_unmarked`: `τ` idle, `v` the
call's), and no operation in flight borrowing through `g`'s slot
(`Discipline.refSwap_notLender`, from the discipline at `τ`, whoever
holds `g`: in this fixture another thread does, and the lemma asks
nothing of who); the lift's conditions after the exchange; and
the end `K` at every state at the drops' view (`V₄`). -/
theorem rLifts {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {K : RunState → Prop}
    (hK : ∀ τ : RunState, τ.g.V = V₄ → K τ) (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILifts A Ψ tQ tQ hf (fun _ => False) (fun τ _ => τ.g.CallIdle ∧ K τ) κ
      (CallState.entry rxs κ.g.V κ.g.rd) rEvents := by
  rw [hV, hrd]
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (rRun (E := E)).iLifts (Ψ := Ψ) (fun _ h => h) hA hd hl ht (fun _ => GState.callIdle_nil hmk)
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h) ⟨.inr fun _ _ _ _ h => h, ?_⟩
  intro τ hS hVτ _ hdτ _ _ hAτ
  have hτi : τ.g.CallIdle := hS.2.1
  refine ⟨fun _ _ h => (by cases h), ?_⟩
  dsimp only [IRestartsP]
  refine ⟨fun h => h, fun _ h => h.elim, fun o b ho hb => ⟨fun _ => ⟨?_, fun e => nomatch e⟩, fun h => ?_⟩,
    fun hd₁ _ _ hA₁ => ⟨fun _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ⟨hτi, hK _ rfl⟩⟩⟩
  · have ho' := ho
    rw [hVτ, show Vm.heap 0x100 = some (gO (-2) 0x40) by rw [Vm_heap]; rfl] at ho
    cases ho
    rw [show t₁.view.heap 0x100 = some (gO (-2) 0x80) by show V₂.heap 0x100 = _; rw [V₂_heap]; rfl] at hb
    cases hb
    refine ⟨⟨16, [0x40], rfl⟩, by decide, fun y z hy hr => ?_, fun P R hm a _ hP => ?_,
      hdτ.refSwap_notLender ho' rfl _⟩
    · rw [refs_g80] at hy
      obtain rfl := List.mem_singleton.mp (List.count_pos_iff.mp hy)
      obtain rfl := ownedReach_leaf (fun o ho => by
        rw [hVτ, show Vm.heap 0x80 = some (wO (-1)) by rw [Vm_heap]; rfl] at ho
        cases ho; rfl) hr
      exact ⟨wO (-1), by rw [hVτ, Vm_heap]; rfl, by decide,
        (hdτ.callAccessible_unmarked hτi (.root (.inl (by
          rw [hAτ.mine]
          exact Nat.lt_of_lt_of_le (show 0 < argRefs rxs 0x80 by decide) (Nat.le_add_right _ _))))).1⟩
    · rcases List.mem_cons.mp hm with e | hm
      · cases e; exact hP.elim
      · exact (hΨ P R hm a hP).elim
  · rw [hVτ, show Vm.heap 0x100 = some (gO (-2) 0x40) by rw [Vm_heap]; rfl] at ho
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

/-- **The other threads' steps the execution takes** (`IEnvSteps`): the
mark's segment the call's walk alone (`MarkSegment.solo`, `v` private),
which leaves the event's view and bytes (`MarkWrites`, the count word
of `v` pinned, `eq_writeBytes`). -/
theorem rEnvSteps {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = V₁)
    (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hD : κ.g.D = []) (hheld : κ.g.held 0x80 = 1) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) :
    IEnvSteps A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents := by
  have ho : κ.g.V.heap 0x80 = some (wO 1) := by rw [hV]; rfl
  have hm1 : κ.mine 0x80 = 1 := by rw [hm]; decide
  obtain ⟨hOA, hDA, hPR⟩ := vPrivate (hf := hf) (by rw [hV, V₁_heap]) hm1 hheld hpend hD
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (Ψ := Ψ) (Q₀ := tQ) hd hl (GState.callIdle_nil hmk) ho
    (by decide) (by omega) (vMarkPre (by rw [hV, V₁_heap])) (vMarkSet ho) (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil hmk x) hOA hDA hPR (vWalk_run ho) rfl
  have hVτ : V = Vm := by rw [hW.1, hV]; rfl
  have hrdτ : rd = rdm := by
    rw [eq_writeBytes (rcBytes_length _) (fun x hx => hW.2.1 x (by simpa using hx))
      (hW.2.2 0x80 (List.mem_singleton_self _) (wO 1) ho), hrd]
    rfl
  rw [hV, hrd]
  exact ⟨_, hS, hVτ, hrdτ, fun _ _ _ => by intros; simp only [IEnvStepsP]; intros; trivial⟩

/-- **The lifted run of the execution** (`ILifts.trace`), under
`rLifts`' and `rEnvSteps`' premises: the call's walk of `v`, the
exchange and the drops, lifted. -/
theorem rTrace {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = []) (hD : κ.g.D = []) (hheld : κ.g.held 0x80 = 1)
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ τ, ILiftTrace A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents τ := by
  have hA : κ.At (CallState.entry rxs κ.g.V κ.g.rd) :=
    ⟨rfl, rfl, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hI := rLifts (E := E) (K := fun _ => True) (fun _ _ => trivial) hΨ hV hrd hm hmt hmk hd hl ht
  have hR : IRun E (fun _ => False) (CallState.entry rxs κ.g.V κ.g.rd) rEvents t₃ := by
    rw [hV, hrd]; exact rRun
  exact ILifts.trace (fun _ h => h) (fun _ h => h.elim) hR hI
    (rEnvSteps hV hrd hm hmk hpend hD hheld hd hl) hA hd hl ht

/-! ### The application -/

def rSpecs : CodeSpecs := fun fn => if fn = 0x5000 then some refSetSpec else none

theorem rProg : ApplyPhaseProg (.exact 0x180) (V₀, rd₀) = some [.dec 0x180] := rfl

theorem decf : DecRef 0x180 V₀ rd₀ (.ok (V₁, rd₁)) :=
  ⟨fO (-2), rfl, by
    rw [show decRef (fO (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨fO (-2), rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₀ 0x180 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

def rlog : ApplyPhaseLog := [([], (V₁, rd₁))]

def rObs : ApplyObsI ApplyPhaseLog := .exact ⟨[], rlog, (V₁, rd₁)⟩ ⟨0x5000, 2, []⟩ [] rIo (box 0) (V₄, rd₄) []

theorem rExecI : refSetSpec.ExecI ([] ++ rxs) V₁ rd₁ rIo (.ok (box 0, V₄, rd₄)) :=
  show rxs = rxs ∧ V₁ = V₁ ∧ rd₁ = rd₁ ∧ rIo = rIo ∧ _ = _ from ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`lean_apply_2(f, g, v)`, the code `Ref.set g v` with `v`
unshared**: `f` released, the code's execution `rIo`. -/
theorem rApplyS (E : RuntimeEnv A) :
    ApplyAuxI rSpecs (ApplyPhaseS A E) 1 0x180 rxs (V₀, rd₀) rObs (.ok (box 0, V₄, rd₄)) :=
  .exact (hdr := (fO (-2)).1) (by decide) rfl (by decide)
    ⟨[.dec 0x180], (V₁, rd₁), rProg, rfl, by simp [rlog], .cons decf (.nil _), fun _ _ _ h => by cases h⟩
    ⟨refSetSpec, rfl, trivial, rExecI⟩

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
      rw [hτ, V₄_heap]; rfl)
    hΨ₁ hV hrd rfl hmt rfl hd hl ht

theorem rargs (q : Nat) : argRefs (0x180 :: rxs) q ≤ rs.mine q := ApplyRefSet.rargs q

theorem rEnv (E₀ : RuntimeEnv A) :
    ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) rBi rs 0x180 rxs rObs := by
  refine ⟨rfl, rs, .nil _, fun _ _ ps hps => ?_⟩
  obtain rfl := Option.some.inj (rProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost _ => ?_⟩
  obtain ⟨L₂, -, hu⟩ := hpost
  have hV : u'.g.V = V₁ := by rw [hu]
  have hrd : u'.g.rd = rd₁ := by rw [hu]
  have hmk : u'.g.marks = [] := by rw [hu]; rfl
  have hpend : u'.g.pend = [] := by rw [hu]; rfl
  have hD : u'.g.D = [] := by rw [hu]; rfl
  have hheld : u'.g.held 0x80 = 1 := by rw [hu]; rfl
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
  obtain ⟨τ, htr⟩ := rTrace (E := E₀) (κ := u'.callee (argRefs ([] ++ rxs))) hΨ₁ hV hrd rfl
    (fun _ h => h) hmk hpend hD hheld hdc hlc ht
  exact ⟨τ, htr, fun _ => ⟨rfl, _, .nil _, trivial⟩⟩

/-- **The application with the walking mark as one run of the
caller's** (`ApplyAuxI.nestRunS`): from `rs`, to `g` holding `v` at
`-1` (multi-threaded since the walk), the call holding none of its
arguments, its frame's tokens its caller's, idle. -/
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

end Shared

/-! ## (b) A ref only the call and its caller hold

The same code on a `g` no other thread holds: the call's reference
(the argument) and its caller's frame's (the caller holds `g` twice and
passes one) are all of `g`'s references, so `g` is beyond the other
threads' reach at the mark segment's start, and `w`, at `-1`, is held
only through `g`'s field. The exchange's lender-slot clause is
discharged through `MarkSegmentP.pendOff` on purpose: this witness is
the non-vacuity check of A3d-4W-a's private-segment lemmas
(`MarkSegmentP.private`, `DisciplineP.not_mem_pend_nodes`), with no
appeal to `Discipline.refSwap_notLender`. After the exchange the call's
drop of `w`, at `-1`, frees it (a `Deletion`); then the drop of `g`. -/

namespace Private

/-- At the application's start: `w` at `-1` (`g`'s edge only), `v`
unshared at `1` (the call's), `g` at `-2` (both the caller's), `f` at
`-2` (the call's and another thread's). -/
def V₀ : AllocView := ⟨rH (-1) 1 (-2) (-2) 0x40, [], rblocks⟩

def rd₀ : ByteReader := readerOf (ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40)

/-- After the release's `lean_dec_ref(f)`: the code's entry. -/
def V₁ : AllocView := { V₀ with heap := V₀.heap.setRc 0x180 (-1) }

def rd₁ : ByteReader := writeBytes rd₀ 0x180 (rcBytes (-1))

/-- After the mark of `v`: its count `markMtRc 1 = -1`. -/
def Vm : AllocView := { V₁ with heap := V₁.heap.markRc [0x80] markMtRc }

def rdm : ByteReader := writeBytes rd₁ 0x80 (rcBytes (markMtRc 1))

/-- After the exchange: `g` holds `v`, the call `w`. -/
def V₂ : AllocView := { Vm with heap := Vm.heap.set 0x100 (gO (-2) 0x80) }

def rd₂ : ByteReader := writeBytes rdm 0x100 (gO (-2) 0x80).encode

/-- `w` freed: the heap after the call's drop of it at `-1`. -/
def H₃ : LeanHeap := fun c => if c = 0x40 then none else V₂.heap c

def V₃ : AllocView := { V₂ with heap := H₃, blocks := V₂.blocks.filter fun b => b.1 ∉ [0x40] }

/-- After the code's drop of `g` (`-1`), `w` freed. -/
def V₄ : AllocView := { V₃ with heap := V₃.heap.setRc 0x100 (-1) }

def rd₄ : ByteReader := writeBytes rd₂ 0x100 (rcBytes (-1))

theorem V₁_heap : V₁.heap = rH (-1) 1 (-2) (-1) 0x40 := rH_setRc180 _ _ _ _ _ _

theorem Vm_eq : Vm.heap = V₁.heap.setRc 0x80 (markMtRc 1) :=
  markRc_single (H := V₁.heap) (x := 0x80) (o := wO 1) rfl markMtRc

theorem Vm_heap : Vm.heap = rH (-1) (-1) (-2) (-1) 0x40 := by
  rw [Vm_eq, V₁_heap, markMtRc_one, rH_setRc80]

theorem V₂_heap : V₂.heap = rH (-1) (-1) (-2) (-1) 0x80 := by
  show Vm.heap.set 0x100 (gO (-2) 0x80) = _
  rw [Vm_heap, rH_set100]

theorem H₃_some {c : Nat} {o : Obj} (h : H₃ c = some o) :
    (c = 0x80 ∧ o = wO (-1)) ∨ (c = 0x100 ∧ o = gO (-2) 0x80) ∨ (c = 0x180 ∧ o = fO (-1)) := by
  unfold H₃ at h
  split at h
  · cases h
  · next hc =>
    rw [V₂_heap] at h
    rcases rH_some h with ⟨e, -⟩ | h' | h' | h'
    · exact absurd e hc
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')

theorem H₃_100 : H₃ 0x100 = some (gO (-2) 0x80) := by
  show (if (0x100 : Nat) = 0x40 then none else V₂.heap 0x100) = _
  rw [V₂_heap]; rfl

theorem V₄_100 : V₄.heap 0x100 = some (gO (-1) 0x80) := by
  show (if (0x100 : Nat) = 0x100 then (H₃ 0x100).map fun o => ({ o.1 with rc := -1 }, o.2) else H₃ 0x100) = _
  rw [H₃_100]; rfl

/-! ### The caller's state -/

def rheldL : List (Nat × Nat) := [(0x80, 1), (0x100, 2), (0x180, 2)]

def rmineL : List (Nat × Nat) := [(0x80, 1), (0x100, 2), (0x180, 1)]

/-- The call holds `f`, `v` and `g` twice (its frame's and the
argument); another thread `f`; no thread `w`. -/
def rs : RunState :=
  ⟨⟨V₀, rd₀, heldOf rheldL, [], [], [], [], [], [], []⟩, heldOf rmineL, fun _ => False, fun _ => False⟩

theorem rwf : V₀.WF A rd₀ := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList (ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40) b.1).any
        fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

theorem rle (q : Nat) : rs.mine q + thf q ≤ rs.g.held q := by
  by_cases h : q ∈ [0x40, 0x80, 0x100, 0x180]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · show heldOf rmineL q + 0 ≤ heldOf rheldL q
    rw [rheldOf_keys (by decide) h]; exact Nat.zero_le _

theorem rdisc : Discipline tQ thf rs where
  inv := show GlobalInv V₀ (heldOf rheldL) [] [] from
    ⟨globalCount_of_check (l := ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_ofList (ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40)
  markHeld_le := RunState.markHeld_le_of_nil rfl rle
  committed := RunState.committed_of_nil rfl rle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (ApplyRefSet.rl (-1) 1 (-2) (-2) 0x40)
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

/-! ### The code's execution -/

def t₁ : CallState := ⟨V₂, rd₂, ApplyRefSet.t₁.held, [], []⟩

def t₂ : CallState := ⟨V₃, rd₂, ApplyRefSet.t₂.held, [], []⟩

def t₃ : CallState := ⟨V₄, rd₄, ApplyRefSet.t₃.held, [], []⟩

/-- The code's events: the walking mark of `v`, the exchange, the drop
of `w` (a deletion), the drop of `g`. -/
def rEvents : List CallEvent := [.mark 0x80 [] Vm rdm, .refSwap .swap 0x100 t₁, .own t₂, .own t₃]

def rIo : ICallObs := ⟨rEvents, none⟩

/-- **`fun g v => g.set v` on the private `g`, `v` unshared**: the one
execution `rIo` from the entry at `V₁` and `rd₁`, returning `box 0`,
sequential (the walking mark as `lean_mark_mt` returns alone, the
exchange the call's own, `ICallObs.SeqX`, `rSeqX`) and so among other
threads. -/
def refSetSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = rxs ∧ V = V₁ ∧ rd = rd₁ ∧ io = rIo ∧ out = .ok (box 0, V₄, rd₄)

theorem notFast (h : IsScalar 0x80 ∨ ∃ o, V₁.heap 0x80 = some o ∧ isUnshared o.1.rc = false) : False := by
  rcases h with h | ⟨o, ho, hu⟩
  · exact absurd h (by decide)
  · rw [show V₁.heap 0x80 = some (wO 1) from rfl] at ho
    cases ho; exact absurd hu (by decide)

theorem markRetW : MarkRet V₁.heap rd₁ 0x80 [] Vm.heap rdm := by
  refine ⟨vWalk V₁.heap, vWalk_run rfl, rfl, rfl, fun c hc => ?_, fun c hc o ho => ?_,
    fun c hc o ho y h1 h2 => ?_⟩
  · rw [Vm_eq]; rfl
  · obtain rfl := List.mem_singleton.mp hc
    rw [show V₁.heap 0x80 = some (wO 1) from rfl] at ho
    cases ho; exact writeBytes_bytesAt _ _ _
  · obtain rfl := List.mem_singleton.mp hc
    unfold rdm writeBytes
    rw [rcBytes_length]
    split
    · omega
    · rfl

theorem swapWrites : WritesOnly rdm rd₂ 0x100 (gO (-2) 0x40).extent := fun x hx =>
  writeBytes_writesOnly rdm 0x100 _ x (by
    have : (gO (-2) 0x80).encode.length = 16 := by decide
    have : (gO (-2) 0x40).extent = 16 := by decide
    omega)

theorem swapEffect : RefSwapEffect A (fun _ => False) .swap (CallState.entry rxs Vm rdm) 0x100 t₁ :=
  ⟨gO (-2) 0x40, 16, 0x40, 0x80, rd₂, .root (.inl (show 0 < argRefs rxs 0x100 by decide)),
    show Vm.heap 0x100 = _ by rw [Vm_heap]; rfl, rfl,
    ⟨by decide, by decide⟩,
    .inl ⟨by decide, .inr (.inr ⟨wO (-1), show Vm.heap 0x80 = _ by rw [Vm_heap]; rfl, by decide⟩)⟩,
    fun q => by
      show (ObjBody.sealed .ref 16 [0x80]).refs.count q ≤ argRefs rxs q
      rw [refs_g80]
      by_cases h : q = 0x80
      · subst h; decide
      · simp [Ne.symm h],
    swapWrites, by decide, rfl⟩

/-- `w`'s deletion at `-1`: nothing else changes (`w` has no field). -/
theorem delw : Deletion V₂.heap 0x40 [0x40] H₃ where
  nodup := by decide
  head := rfl
  lifo := ⟨1, by decide⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨wO (-1), by rw [V₂_heap]; rfl, by decide +revert⟩
  freed c hc := by simp at hc; subst hc; rfl
  survivors c o hc hcF := by
    have hc' := hc
    rw [V₂_heap] at hc'
    rcases rH_some hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (List.mem_singleton_self _) hcF
    · exact ⟨-1, by decide, by decide⟩
    · exact ⟨-2, by decide, by decide⟩
    · exact ⟨-1, by decide, by decide⟩
  absent c hc := by
    show (if c = 0x40 then none else V₂.heap c) = none
    split
    · rfl
    · exact hc

/-- The call's drop of `w` at `-1` frees it. -/
theorem decw : DecRef 0x40 V₂ rd₂ (.ok (V₃, rd₂)) :=
  ⟨wO (-1), by rw [V₂_heap]; rfl, by
    rw [show decRef (wO (-1)).1.rc = none by decide]
    refine ⟨[0x40], H₃, delw, rfl, fun x _ _ _ => rfl, fun c o o' hc hc' hne => ?_⟩
    rcases H₃_some hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [V₂_heap] at hc; cases hc; exact absurd rfl hne⟩

theorem dec100 : DecRef 0x100 V₃ rd₂ (.ok (V₄, rd₄)) :=
  ⟨gO (-2) 0x80, H₃_100, by
    rw [show decRef (gO (-2) 0x80).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨gO (-2) 0x80, H₃_100, rfl, fun x hx =>
      writeBytes_writesOnly rd₂ 0x100 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

theorem taskFree₃ : TaskFree V₃.heap 0x100 := fun _ _ o ho _ => by
  rcases H₃_some ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro _ _ e <;> cases e

theorem rRun {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry rxs V₁ rd₁) rEvents t₃ :=
  .mark (.inr (show 0 < argRefs rxs 0x80 by decide)) (by decide) (vMarkPre V₁_heap)
    (fun h => (notFast h).elim) markRetW
    (.refSwap swapEffect
      (.own (.drop (show 0 < ApplyRefSet.t₁.held 0x40 by decide) (ApplyRefSet.taskFree_of V₂_heap) decw)
        (.own (.drop (show 0 < ApplyRefSet.t₂.held 0x100 by decide) taskFree₃ dec100)
          (.nil _))))

/-- **The walking mark's whole-view result** (`MarkMtResult`, what
`CallEvent.SeqX` asks of a mark event): `v`, unshared with no field,
the one object marked (`MarkSet`), its count word written to
`markMtRc 1` (`MarkWrites`), as `lean_mark_mt` returns alone. -/
theorem markMtRetW : MarkMtResult 0x80 V₁ rd₁ (.ret Vm rdm) := by
  have hv : V₁.heap 0x80 = some (wO 1) := rfl
  have hr : (wO 1).2.refs = [] := by decide
  refine ⟨[0x80], ⟨by decide, fun c hc => ?_, fun _ _ _ => List.mem_singleton_self _,
    fun c hc o ho b hb => ?_⟩, rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact .root hv (by decide)
  · obtain rfl := List.mem_singleton.mp hc
    rw [hv] at ho; cases ho; rw [hr] at hb; cases hb
  · exact writeBytes_writesOnly rd₁ 0x80 _ x (by
      rw [rcBytes_length]; exact hx 0x80 (List.mem_singleton_self _))
  · obtain rfl := List.mem_singleton.mp hc
    rw [hv] at ho; cases ho; exact writeBytes_bytesAt _ _ _

/-- **The execution is a sequential one, its exchange admitted**
(`ICallObs.SeqX`): the walking mark returns as `lean_mark_mt` does alone
(`markMtRetW`), then the exchange and the two drops, the call's own; no
end. -/
theorem rSeqX : rIo.SeqX (CallState.entry rxs V₁ rd₁) :=
  ⟨⟨markMtRetW, trivial⟩, fun _ h => nomatch h⟩

/-- **The code is legal among other threads** (`CodeSpec.LegalI`): its
one execution is sequential with its mark and exchange (`rSeqX`), and
ends as `ICallPost` asks, asking for no storage. -/
theorem rLegal (E : RuntimeEnv A) (xs : List Nat) (V : AllocView) (rd : ByteReader) :
    refSetSpec.LegalI E xs V rd := by
  refine ⟨fun io out hx => ⟨hx, ?_⟩, fun io out hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact rSeqX
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨⟨by decide, rfl, t₃, rRun, rfl, rfl, ApplyRefSet.t₃_held, rfl, rfl⟩, by decide⟩

/-! ### What the lift asks of it -/

/-- **`g` is beyond the other threads' and the deletions' reach at the
entry's view** when the call and its caller hold all of `g`'s
references (`hg`) and nothing is being deleted: no object has an edge
to `g` (`reach_root`), and `g` is no root. -/
theorem gPrivate {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = V₁)
    (hg : κ.g.held 0x100 ≤ κ.mine 0x100 + hf 0x100) (hD : κ.g.D = []) :
    ¬ Accessible hf κ 0x100 ∧ ¬ DelAccess κ 0x100 := by
  have hH : κ.g.V.heap = rH (-1) 1 (-2) (-1) 0x40 := by rw [hV, V₁_heap]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases reach_root (.inr rfl) hH h with h | ⟨⟨o, ho, h0⟩, -⟩
    · omega
    · rw [hH, show rH (-1) 1 (-2) (-1) 0x40 0x100 = some (gO (-2) 0x40) from rfl] at ho
      cases ho; exact absurd h0 (by decide)
  · have h' : 0x100 ∈ κ.g.D := reach_root (.inr rfl) hH h
    rw [hD] at h'; cases h'

/-- **What the lift asks of the execution on the private `g`**
(`ILifts`, through `IRun.iLifts`), under `Shared.rLifts`' premises with
the call and its caller holding all of `g`'s references (`hg`) and
nothing being deleted (`hD`): at every end `τ` of the mark's segment
under the same conditions as there, the exchange's `RefSwapOK` at `τ`, its lender-slot clause from
`MarkSegmentP.pendOff` (`g` beyond the other threads' and the
deletions' reach at the segment's start, `gPrivate`: so no operation in
flight at `τ` has `g` among its nodes), deliberately not from
`Discipline.refSwap_notLender`; the lift's conditions after the
exchange; and the end `K` at every state at the drops' view (`V₄`). -/
theorem rLifts {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A} {K : RunState → Prop}
    (hK : ∀ τ : RunState, τ.g.V = V₄ → K τ) (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hD : κ.g.D = []) (hg : κ.g.held 0x100 ≤ κ.mine 0x100 + hf 0x100)
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ILifts A Ψ tQ tQ hf (fun _ => False) (fun τ _ => τ.g.CallIdle ∧ K τ) κ
      (CallState.entry rxs κ.g.V κ.g.rd) rEvents := by
  have ⟨hAg, hDg⟩ := gPrivate hV hg hD
  have hxg : 0 < κ.mine 0x100 + hf 0x100 := by
    rw [hm]; exact Nat.lt_of_lt_of_le (show 0 < argRefs rxs 0x100 by decide) (Nat.le_add_right _ _)
  rw [hV, hrd]
  have hA : κ.At (CallState.entry rxs V₁ rd₁) :=
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  refine (rRun (E := E)).iLifts (Ψ := Ψ) (fun _ h => h) hA hd hl ht (fun _ => GState.callIdle_nil hmk)
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h) ⟨.inr fun _ _ _ _ h => h, ?_⟩
  intro τ hS hVτ _ hdτ _ _ hAτ
  have hτi : τ.g.CallIdle := hS.2.1
  refine ⟨fun _ _ h => (by cases h), ?_⟩
  dsimp only [IRestartsP]
  refine ⟨fun h => h, fun _ h => h.elim, fun o b ho hb => ⟨fun _ => ⟨?_, fun e => nomatch e⟩, fun h => ?_⟩,
    fun hd₁ _ _ hA₁ => ⟨fun _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ⟨hτi, hK _ rfl⟩⟩⟩
  · rw [hVτ, show Vm.heap 0x100 = some (gO (-2) 0x40) by rw [Vm_heap]; rfl] at ho
    cases ho
    rw [show t₁.view.heap 0x100 = some (gO (-2) 0x80) by show V₂.heap 0x100 = _; rw [V₂_heap]; rfl] at hb
    cases hb
    refine ⟨⟨16, [0x40], rfl⟩, by decide, fun y z hy hr => ?_, fun P R hm a _ hP => ?_,
      fun _ => hS.pendOff (fun _ h => h) (fun _ h h' => (h' h).elim) hd hxg hAg hDg⟩
    · rw [refs_g80] at hy
      obtain rfl := List.mem_singleton.mp (List.count_pos_iff.mp hy)
      obtain rfl := ownedReach_leaf (fun o ho => by
        rw [hVτ, show Vm.heap 0x80 = some (wO (-1)) by rw [Vm_heap]; rfl] at ho
        cases ho; rfl) hr
      exact ⟨wO (-1), by rw [hVτ, Vm_heap]; rfl, by decide,
        (hdτ.callAccessible_unmarked hτi (.root (.inl (by
          rw [hAτ.mine]
          exact Nat.lt_of_lt_of_le (show 0 < argRefs rxs 0x80 by decide) (Nat.le_add_right _ _))))).1⟩
    · rcases List.mem_cons.mp hm with e | hm
      · cases e; exact hP.elim
      · exact (hΨ P R hm a hP).elim
  · rw [hVτ, show Vm.heap 0x100 = some (gO (-2) 0x40) by rw [Vm_heap]; rfl] at ho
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

/-- **The other threads' steps the execution takes** (`IEnvSteps`): as
in `Shared.rEnvSteps`, the mark's segment the call's walk alone. -/
theorem rEnvSteps {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} (hV : κ.g.V = V₁)
    (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmk : κ.g.marks = []) (hpend : κ.g.pend = [])
    (hD : κ.g.D = []) (hheld : κ.g.held 0x80 = 1) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) :
    IEnvSteps A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents := by
  have ho : κ.g.V.heap 0x80 = some (wO 1) := by rw [hV]; rfl
  have hm1 : κ.mine 0x80 = 1 := by rw [hm]; decide
  obtain ⟨hOA, hDA, hPR⟩ := vPrivate (hf := hf) (by rw [hV, V₁_heap]) hm1 hheld hpend hD
  obtain ⟨V, rd, K, hS, hW, -⟩ := MarkSegment.solo (Ψ := Ψ) (Q₀ := tQ) hd hl (GState.callIdle_nil hmk) ho
    (by decide) (by omega) (vMarkPre (by rw [hV, V₁_heap])) (vMarkSet ho) (fun _ _ h => h)
    (fun x _ => GState.not_reserved_nil hmk x) hOA hDA hPR (vWalk_run ho) rfl
  have hVτ : V = Vm := by rw [hW.1, hV]; rfl
  have hrdτ : rd = rdm := by
    rw [eq_writeBytes (rcBytes_length _) (fun x hx => hW.2.1 x (by simpa using hx))
      (hW.2.2 0x80 (List.mem_singleton_self _) (wO 1) ho), hrd]
    rfl
  rw [hV, hrd]
  exact ⟨_, hS, hVτ, hrdτ, fun _ _ _ => by intros; simp only [IEnvStepsP]; intros; trivial⟩

theorem rTrace {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hpend : κ.g.pend = []) (hD : κ.g.D = []) (hheld : κ.g.held 0x80 = 1)
    (hg : κ.g.held 0x100 ≤ κ.mine 0x100 + hf 0x100)
    (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ τ, ILiftTrace A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents τ := by
  have hA : κ.At (CallState.entry rxs κ.g.V κ.g.rd) :=
    ⟨rfl, rfl, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hI := rLifts (E := E) (K := fun _ => True) (fun _ _ => trivial) hΨ hV hrd hm hmt hmk hD hg hd hl ht
  have hR : IRun E (fun _ => False) (CallState.entry rxs κ.g.V κ.g.rd) rEvents t₃ := by
    rw [hV, hrd]; exact rRun
  exact ILifts.trace (fun _ h => h) (fun _ h => h.elim) hR hI
    (rEnvSteps hV hrd hm hmk hpend hD hheld hd hl) hA hd hl ht

/-! ### The application -/

def rSpecs : CodeSpecs := fun fn => if fn = 0x5000 then some refSetSpec else none

theorem rProg : ApplyPhaseProg (.exact 0x180) (V₀, rd₀) = some [.dec 0x180] := rfl

theorem decf : DecRef 0x180 V₀ rd₀ (.ok (V₁, rd₁)) :=
  ⟨fO (-2), rfl, by
    rw [show decRef (fO (-2)).1.rc = some (-1) by decide]
    exact (iteF (by decide)).mpr ⟨fO (-2), rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₀ 0x180 (rcBytes (-1)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

def rlog : ApplyPhaseLog := [([], (V₁, rd₁))]

def rObs : ApplyObsI ApplyPhaseLog := .exact ⟨[], rlog, (V₁, rd₁)⟩ ⟨0x5000, 2, []⟩ [] rIo (box 0) (V₄, rd₄) []

theorem rExecI : refSetSpec.ExecI ([] ++ rxs) V₁ rd₁ rIo (.ok (box 0, V₄, rd₄)) :=
  show rxs = rxs ∧ V₁ = V₁ ∧ rd₁ = rd₁ ∧ rIo = rIo ∧ _ = _ from ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`lean_apply_2(f, g, v)`, the code `Ref.set g v` on the private
`g`**: `f` released, the code's execution `rIo`. -/
theorem rApplyS (E : RuntimeEnv A) :
    ApplyAuxI rSpecs (ApplyPhaseS A E) 1 0x180 rxs (V₀, rd₀) rObs (.ok (box 0, V₄, rd₄)) :=
  .exact (hdr := (fO (-2)).1) (by decide) rfl (by decide)
    ⟨[.dec 0x180], (V₁, rd₁), rProg, rfl, by simp [rlog], .cons decf (.nil _), fun _ _ _ h => by cases h⟩
    ⟨refSetSpec, rfl, trivial, rExecI⟩

/-- The continuation: `g` holds `v`, at `-1`, and `w` is freed. -/
def rP : Nat → RunState → Prop := fun _ u =>
  u.g.V.heap 0x100 = some (gO (-1) 0x80) ∧ u.g.V.heap 0x40 = none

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
      show τ.g.V.heap 0x100 = some (gO (-1) 0x80) ∧ τ.g.V.heap 0x40 = none
      rw [hτ]; exact ⟨V₄_100, rfl⟩)
    hΨ₁ hV hrd rfl hmt rfl rfl (show rs.g.held 0x100 - single 0x180 0x100 ≤ argRefs ([] ++ rxs) 0x100 +
      (thf 0x100 + (rs.mine 0x100 - single 0x180 0x100 - argRefs ([] ++ rxs) 0x100)) by decide) hd hl ht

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

theorem rEnv (E₀ : RuntimeEnv A) :
    ApplyEnvStepsS A [] tQ tQ thf (fun _ es => es = []) rBi rs 0x180 rxs rObs := by
  refine ⟨rfl, rs, .nil _, fun _ _ ps hps => ?_⟩
  obtain rfl := Option.some.inj (rProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost _ => ?_⟩
  obtain ⟨L₂, -, hu⟩ := hpost
  have hV : u'.g.V = V₁ := by rw [hu]
  have hrd : u'.g.rd = rd₁ := by rw [hu]
  have hmk : u'.g.marks = [] := by rw [hu]; rfl
  have hpend : u'.g.pend = [] := by rw [hu]; rfl
  have hD : u'.g.D = [] := by rw [hu]; rfl
  have hheld : u'.g.held 0x80 = 1 := by rw [hu]; rfl
  have hheldg : u'.g.held 0x100 = 2 := by rw [hu]; rfl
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
  have hg : (u'.callee (argRefs ([] ++ rxs))).g.held 0x100 ≤
      (u'.callee (argRefs ([] ++ rxs))).mine 0x100 + u'.calleeHf thf (argRefs ([] ++ rxs)) 0x100 := by
    show u'.g.held 0x100 ≤ argRefs rxs 0x100 + (thf 0x100 + (u'.mine 0x100 - argRefs rxs 0x100))
    rw [hheldg, hm]
    decide
  obtain ⟨τ, htr⟩ := rTrace (E := E₀) (κ := u'.callee (argRefs ([] ++ rxs))) hΨ₁ hV hrd rfl
    (fun _ h => h) hmk hpend hD hheld hg hdc hlc ht
  exact ⟨τ, htr, fun _ => ⟨rfl, _, .nil _, trivial⟩⟩

/-- **The application on the private `g` as one run of the caller's**
(`ApplyAuxI.nestRunS`): from `rs`, to `g` holding `v` at `-1` (the
caller's frame's reference left) and `w` freed, the call holding none of
its arguments, its frame's tokens its caller's, idle. -/
theorem rApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ thf c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x180 :: rxs) q ≤ u₁.mine q) (OtherStep A [] tQ thf) c p rs u ∧
      u.g.V = V₄ ∧ u.g.rd = rd₄ ∧
      (∀ q, u.mine q + argRefs (0x180 :: rxs) q = rs.mine q + resultRefs (box 0) q) ∧
      u.hfTok = rs.hfTok ∧ u.g.CallIdle ∧ u.g.V.heap 0x100 = some (gO (-1) 0x80) ∧
      u.g.V.heap 0x40 = none := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP⟩ :=
    ApplyAuxI.nestRunS (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (rApplyS E) rs rfl rfl (rDom E) (rEnv E)
      rdisc rlaid rtoks (GState.callIdle_nil rfl) rargs
  exact ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP.1, hP.2⟩

end Private

end LeanObjectModelTests.ApplyRefSetWalk
