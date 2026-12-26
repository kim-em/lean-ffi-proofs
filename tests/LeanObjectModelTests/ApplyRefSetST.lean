/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.ApplyRefSet

/-!
# The single-threaded `Ref.set` called through `lean_apply_2` (`ApplyRefSetST.lean`)

`ApplyRefSet.lean`'s application with `g` single-threaded, the apply-level
twin of `RefST.lean`'s code-level `SwapSeqST` (REFST-SETTEST). It is
non-vacuity of the application among other threads (`ApplyAuxI`,
`ApplyDomS`, `ApplyEnvStepsS`, `ApplyAuxI.nestRunS`) at a code whose
execution stores into an unshared ref: the exchange is lifted as the
call's own in-place update (`RefSwapEffect.ownRefUpd`), through
`RefSwapDom`'s single-threaded branch at the callee's frame.

The application is `lean_apply_2(f, g, v)` from `rs`:
- `f` (`0x180`) is a shared closure (`-2`, held by the call and another
  thread) of the code `refSetSpec` (`fun g v => g.set v`, arity 2, nothing
  captured);
- `g` (`0x100`) is a single-threaded ref at count 2, held by the call and
  by its caller's frame (`hfS`), and by no other thread. It holds `w`
  (`0x40`, at `-2`: `g`'s edge and another thread's reference);
- `v` (`0x80`) is an unshared constructor at count 1 the call holds. The
  store marks nothing, so `v` stays single-threaded at count 1, observable
  at the nested run's end (`rApplyS_run`); a mark would have made it
  multi-threaded.

The saturated arm's release of the shared `f` is `lean_dec_ref(f)` (`-1`).
The code then runs `Ref.set g v`:
- `lean_st_ref_swap` on `g`'s single-threaded path (`ref_maybe_mt` fails
  at the count 2): a plain read and store of `v` for `w`, with no mark
  (`IRun.refSwap`, `RefSwapEffect`, `RefSwapPath`'s `0 < rc`). The call
  gives up its reference to `v` to `g`'s slot and gains the slot's
  reference to `w`;
- `Ref.set`'s drop of the old word `w` (`-1`);
- the code's drop of its owned argument `g` (single-threaded, `2` to `1`).

It returns `box 0`.

What is shown:
- **the code's execution is a run of the contract from its entry**
  (`rRun`), sequential with its exchange (`rSeqX`), so the code meets
  `CodeSpec.LegalI` (`rLegal`);
- **what the lift asks of it** (`rLifts`, through `IRun.iLifts`), from
  every callee state of the discipline. The callee is laid out, has
  well-formed tokens, is at the entry's view and bytes, holds exactly the
  arguments, and has no token and no marking record. The exchange's
  domain is `RefSwapDom`'s single-threaded branch: the store's authority
  is the call's own reference to `g` (the new body has none, the call
  one), and `UpdateKeeps` holds under a policy whose levels protect
  nothing. The lifted run follows (`rTrace`, `ILifts.trace`);
- **the application** (`rApplyS`), its domain (`rDom`), its realization
  (`rEnv`) and **its nested run** (`rApplyS_run`), from `rs` to `g`
  holding `v` at count 1, the call holding none of its arguments, idle.

Other threads hold references here (to `w` and `f`) but take no step:
every boundary and phase gap is empty and the execution has no `env`
event. A single-threaded `g` is reached by no other thread
(`RunState.ThreadLocal`), so no other thread could step on it.
-/

namespace LeanObjectModelTests.ApplyRefSetST

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.OwnApply LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLiftI.Release LeanObjectModelTests.ApplyI LeanObjectModelTests.ApplyS
open LeanObjectModelTests.ApplyRefSet (wO gO fO rl rH rH_some rH_setRc40 rH_setRc100 rH_setRc180 rH_set100
  ownedReach_leaf rblocks rheldL rmineL rheldOf_keys rxs refs_g80 argRefs_rxs rBi)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The views and bytes -/

/-- At the application's start: `g` single-threaded at 2. -/
def V₀ : AllocView := ⟨rH (-2) 1 2 (-2) 0x40, [], rblocks⟩

def rd₀ : ByteReader := readerOf (rl (-2) 1 2 (-2) 0x40)

/-- After the release's `lean_dec_ref(f)` (`-1`): the code's entry. -/
def V₁ : AllocView := { V₀ with heap := V₀.heap.setRc 0x180 (-1) }

def rd₁ : ByteReader := writeBytes rd₀ 0x180 (rcBytes (-1))

/-- After the store: `g` holds `v`. -/
def V₂ : AllocView := { V₁ with heap := V₁.heap.set 0x100 (gO 2 0x80) }

def rd₂ : ByteReader := writeBytes rd₁ 0x100 (gO 2 0x80).encode

/-- After `Ref.set`'s drop of `w` (`-1`). -/
def V₃ : AllocView := { V₂ with heap := V₂.heap.setRc 0x40 (-1) }

def rd₃ : ByteReader := writeBytes rd₂ 0x40 (rcBytes (-1))

/-- After the code's drop of `g` (`2` to `1`). -/
def V₄ : AllocView := { V₃ with heap := V₃.heap.setRc 0x100 1 }

def rd₄ : ByteReader := writeBytes rd₃ 0x100 (rcBytes 1)

theorem V₁_heap : V₁.heap = rH (-2) 1 2 (-1) 0x40 := rH_setRc180 _ _ _ _ _ _

theorem V₂_heap : V₂.heap = rH (-2) 1 2 (-1) 0x80 := by
  show V₁.heap.set 0x100 (gO 2 0x80) = _
  rw [V₁_heap, rH_set100]

theorem V₃_heap : V₃.heap = rH (-1) 1 2 (-1) 0x80 := by
  show V₂.heap.setRc 0x40 (-1) = _
  rw [V₂_heap, rH_setRc40]

theorem V₄_heap : V₄.heap = rH (-1) 1 1 (-1) 0x80 := by
  show V₃.heap.setRc 0x100 1 = _
  rw [V₃_heap, rH_setRc100]

/-! ## The caller's state -/

/-- The caller's frame holds `g`. -/
def hfS : Nat → Nat := heldOf [(0x100, 1)]

/-- The call holds `f`, `g` and `v`; its caller's frame `g`; another
thread `w` and `f`. -/
def rs : RunState :=
  ⟨⟨V₀, rd₀, heldOf rheldL, [], [], [], [], [], [], []⟩, heldOf rmineL, fun _ => False, fun _ => False, none⟩

theorem rwf : V₀.WF A rd₀ := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList (rl (-2) 1 2 (-2) 0x40) b.1).any
        fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ rl (-2) 1 2 (-2) 0x40, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧
      ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList (rl (-2) 1 2 (-2) 0x40) b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

theorem rle (q : Nat) : rs.mine q + hfS q ≤ rs.g.held q := by
  by_cases h : q ∈ [0x40, 0x80, 0x100, 0x180]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · show heldOf rmineL q + heldOf [(0x100, 1)] q ≤ heldOf rheldL q
    rw [rheldOf_keys (by decide) h, rheldOf_keys (l := [(0x100, 1)]) (by decide) h]; exact Nat.zero_le _

theorem rdisc : Discipline tQ hfS rs where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V₀ (heldOf rheldL) [] [] from
    ⟨globalCount_of_check (l := rl (-2) 1 2 (-2) 0x40) (by decide), fun _ h => by cases h⟩
  threadLocal := RunState.threadLocal_of_ofList (rl (-2) 1 2 (-2) 0x40)
  markHeld_le := RunState.markHeld_le_of_nil rfl rle
  committed := RunState.committed_of_nil rfl rle
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList (rl (-2) 1 2 (-2) 0x40)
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

theorem rlaid : rs.Laid A hfS := rwf.laid.laidOff

theorem rtoks : rs.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [rs, V₀] at hb

/-! ## The code's execution among other threads -/

/-- After the store: the call holds `w`, `g` holds `v`. -/
def t₁ : CallState :=
  ⟨V₂, rd₂, fun q => argRefs rxs q + (gO 2 0x40).2.refs.count q -
    (ObjBody.sealed .ref 16 [0x80]).refs.count q, [], []⟩

/-- After `Ref.set`'s drop of `w`. -/
def t₂ : CallState := ⟨V₃, rd₃, fun q => t₁.held q - if q = 0x40 then 1 else 0, [], []⟩

/-- After the code's drop of `g`: the call holds nothing. -/
def t₃ : CallState := ⟨V₄, rd₄, fun q => t₂.held q - if q = 0x100 then 1 else 0, [], []⟩

/-- The code's events: the store (no mark on the single-threaded path),
the two drops. -/
def rEvents : List CallEvent := [.refSwap .swap 0x100 t₁, .own t₂, .own t₃]

def rIo : ICallObs := ⟨rEvents, none⟩

/-- **`fun g v => g.set v`** on the single-threaded `g`: the one execution
`rIo` from the entry at `V₁` and `rd₁`, returning `box 0`, sequential
(its exchange the call's own, `ICallObs.SeqX`) and so among other threads
(`ExecI`'s default). -/
def refSetSpec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := xs = rxs ∧ V = V₁ ∧ rd = rd₁ ∧ io = rIo ∧ out = .ok (box 0, V₄, rd₄)

theorem refs_g40 : (gO 2 0x40).2.refs = [0x40] := by decide

theorem t₁_held_ne {q : Nat} (h1 : q ≠ 0x40) (h2 : q ≠ 0x80) (h3 : q ≠ 0x100) : t₁.held q = 0 := by
  show argRefs rxs q + (gO 2 0x40).2.refs.count q - (ObjBody.sealed .ref 16 [0x80]).refs.count q = 0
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

theorem swapWrites : WritesOnly rd₁ rd₂ 0x100 (gO 2 0x40).extent := fun x hx =>
  writeBytes_writesOnly rd₁ 0x100 _ x (by
    have : (gO 2 0x80).encode.length = 16 := by decide
    have : (gO 2 0x40).extent = 16 := by decide
    omega)

/-- **`Ref.set g v` on the single-threaded `g`: the contract's exchange**
of `w` for `v`, a plain read and store (`RefSwapPath`'s `0 < rc`), with
nothing asked of `v`. -/
theorem swapEffect : RefSwapEffect A (fun _ => False) .swap (CallState.entry rxs V₁ rd₁) 0x100 t₁ :=
  ⟨gO 2 0x40, 16, 0x40, 0x80, rd₂, .root (.inl (show 0 < argRefs rxs 0x100 by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by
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

/-- The code's drop of the single-threaded `g`, `2` to `1`. -/
theorem dec100 : DecRef 0x100 V₃ rd₃ (.ok (V₄, rd₄)) :=
  ⟨gO 2 0x80, rfl, by
    rw [show decRef (gO 2 0x80).1.rc = some 1 by decide]
    exact (iteF (by decide)).mpr ⟨gO 2 0x80, rfl, rfl, fun x hx =>
      writeBytes_writesOnly rd₃ 0x100 (rcBytes 1) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩⟩

/-- **The execution is a run of the contract from the entry** (`IRun`):
the store, the two drops. -/
theorem rRun {E : RuntimeEnv A} : IRun E (fun _ => False) (CallState.entry rxs V₁ rd₁) rEvents t₃ :=
  .refSwap swapEffect
    (.own (.drop (show 0 < t₁.held 0x40 by decide) (ApplyRefSet.taskFree_of V₂_heap) dec40)
      (.own (.drop (show 0 < t₂.held 0x100 by decide) (ApplyRefSet.taskFree_of V₃_heap) dec100) (.nil _)))

/-- **The execution is a sequential one, its exchange admitted**
(`ICallObs.SeqX`): the store and the two drops, the call's own; no end. -/
theorem rSeqX : rIo.SeqX (CallState.entry rxs V₁ rd₁) := ⟨trivial, fun _ h => nomatch h⟩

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

/-- **The store's domain** (`RefSwapDom`'s single-threaded branch): `g`
is at the count 2, so not on the atomic path; the call's references hold
`g` beyond what the store takes in (its new body has no reference to
`g`, the call one: `auth`, the call's references, at least the
arguments'); and the store keeps what every level retains
(`UpdateKeeps`), no level protecting anything. -/
theorem rSwapDom {Ψ : RetPolicy} {hf auth : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = V₁) (hauth : 0 < auth 0x100) :
    RefSwapDom Ψ tQ hf auth κ .swap 0x100 t₁ := fun o b ho hb => by
  rw [hV, show V₁.heap 0x100 = some (gO 2 0x40) from rfl] at ho
  cases ho
  rw [show t₁.view.heap 0x100 = some (gO 2 0x80) from rfl] at hb
  cases hb
  refine ⟨fun h => absurd h (by decide), fun _ => ⟨.inl (by rw [refs_g80]; simpa using hauth), ?_⟩⟩
  intro P R hm _ a _ hP _ _ _
  rcases List.mem_cons.mp hm with e | hm
  · cases e; exact hP.elim
  · exact (hΨ P R hm a hP).elim

/-- **What the lift asks of the execution** (`ILifts`, through
`IRun.iLifts`), from every callee state of the discipline, laid out,
with well-formed tokens, at the entry's view and bytes, holding exactly
the arguments and no token, with no marking record (of any thread's),
under a policy whose levels protect nothing: the store outside `Q₀`, its
domain `rSwapDom` at the call's references (the arguments'), the lift's
conditions after it from the discipline there, and the end `K`, asked to
hold at every state whose view is the drops' (`V₄`). -/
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
    (fun _ _ h => by cases h) (fun _ _ h => nomatch h)
    ⟨fun h => h, fun _ h => h.elim, rSwapDom hΨ hV (by decide),
      fun hd₁ _ _ hA₁ => ⟨fun _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => ⟨GState.callIdle_nil hmk, hK _ rfl⟩⟩⟩
  refine ⟨hd₁.callReads_of_at hA₁ (fun _ h => h.elim), fun c _ o ho _ => ?_, fun _ h => h.elim,
    fun _ _ h => h.elim, fun c o ho => ?_⟩
  · rw [show t₁.view.heap = V₂.heap from rfl, V₂_heap] at ho
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨⟨16, by decide⟩, by unfold Packable; decide⟩
    · exact ⟨show (0x180, (fO (-1)).extent) ∈ V₂.blocks by decide, by unfold Packable; decide⟩
  · rw [show t₁.view.heap = V₂.heap from rfl, V₂_heap] at ho
    rcases rH_some ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

/-- The other threads' steps the execution takes: none. -/
theorem rEnvSteps {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} :
    IEnvSteps A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- **The lifted run of the execution** (`ILifts.trace`), under
`rLifts`' premises: a run of the callee's own steps from the entry, the
store its in-place update of `g` (`OwnRefUpd`). -/
theorem rTrace {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState} {E : RuntimeEnv A}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a)
    (hV : κ.g.V = V₁) (hrd : κ.g.rd = rd₁) (hm : κ.mine = argRefs rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline tQ hf κ) (hl : κ.Laid A hf) (ht : κ.g.TokensOK) :
    ∃ τ, ILiftTrace A Ψ tQ tQ hf κ (CallState.entry rxs κ.g.V κ.g.rd) rEvents τ := by
  have hA : κ.At (CallState.entry rxs κ.g.V κ.g.rd) :=
    ⟨rfl, rfl, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  have hI := rLifts (E := E) (K := fun _ => True) (fun _ _ => trivial) hΨ hV hrd hm hmt hmk hd hl ht
  have hR : IRun E (fun _ => False) (CallState.entry rxs κ.g.V κ.g.rd) rEvents t₃ := by
    rw [hV, hrd]; exact rRun
  exact ILifts.trace (fun _ h => h) (fun _ h => h.elim) hR hI rEnvSteps hA hd hl ht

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

/-- The continuation: `g` holds `v`, at count 1. -/
def rP : Nat → RunState → Prop := fun _ u => u.g.V.heap 0x100 = some (gO 1 0x80)

theorem hΨ₁ : ∀ P R, (P, R) ∈ [(tQ, hfS)] → ∀ a, ¬ P a := fun _ _ hm _ hP => by
  cases List.mem_singleton.mp hm; exact hP

/-- **Its domain**: the release's `DropDom` (`f` not exhausted), the
code's contract among other threads at the release's end (`rLegal`,
`rLifts`), and the continuation at every end of the code. -/
theorem rDom (E : RuntimeEnv A) :
    ApplyDomS A [] tQ tQ hfS rSpecs E (fun _ es => es = []) rBi rP 1 rs 0x180 rxs := by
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
      show τ.g.V.heap 0x100 = some (gO 1 0x80)
      rw [hτ]; rfl)
    hΨ₁ hV hrd rfl hmt rfl hd hl ht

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
theorem rEnv (E₀ : RuntimeEnv A) :
    ApplyEnvStepsS A [] tQ tQ hfS (fun _ es => es = []) rBi rs 0x180 rxs rObs := by
  refine ⟨rfl, rs, .nil _, fun _ _ ps hps => ?_⟩
  obtain rfl := Option.some.inj (rProg.symm.trans hps)
  refine ⟨rfl, fun _ u' hpost _ => ?_⟩
  obtain ⟨L₂, -, hu⟩ := hpost
  have hV : u'.g.V = V₁ := by rw [hu]
  have hrd : u'.g.rd = rd₁ := by rw [hu]
  have hmk : u'.g.marks = [] := by rw [hu]; rfl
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
  obtain ⟨τ, htr⟩ := rTrace (E := E₀) (κ := u'.callee (argRefs ([] ++ rxs))) hΨ₁ hV hrd rfl (fun _ h => h)
    hmk hdc hlc ht
  exact ⟨τ, htr, fun _ => ⟨rfl, _, .nil _, trivial⟩⟩

/-- **The application as one run of the caller's**
(`ApplyAuxI.nestRunS`): from `rs`, to `g` holding `v` at count 1 and `v`
still single-threaded at count 1 (no mark), the call holding none of its
arguments (`box 0` returned), its frame's tokens its caller's, idle. The store into the single-threaded `g` is the
callee's own in-place update, under `RefSwapDom`'s single-threaded
branch. -/
theorem rApplyS_run (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (fun c₀ p₀ u₀ u₁ => OwnStepM A [] tQ tQ hfS c₀ p₀ u₀ u₁ ∧
        ∀ q, rs.mine q - argRefs (0x180 :: rxs) q ≤ u₁.mine q) (OtherStep A [] tQ hfS) c p rs u ∧
      u.g.V = V₄ ∧ u.g.rd = rd₄ ∧
      (∀ q, u.mine q + argRefs (0x180 :: rxs) q = rs.mine q + resultRefs (box 0) q) ∧
      u.hfTok = rs.hfTok ∧ u.g.CallIdle ∧ u.g.V.heap 0x100 = some (gO 1 0x80) ∧
      u.g.V.heap 0x80 = some (wO 1) := by
  obtain ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP⟩ :=
    ApplyAuxI.nestRunS (Ψ := []) (fun _ h => h) (fun _ h _ => h.elim) (rApplyS E) rs rfl rfl (rDom E) (rEnv E)
      rdisc rlaid rtoks (GState.callIdle_nil rfl) rargs
  exact ⟨c, p, u, hr, hV, hrd, hm, htk, hi, hP, by rw [hV]; rfl⟩

end LeanObjectModelTests.ApplyRefSetST
