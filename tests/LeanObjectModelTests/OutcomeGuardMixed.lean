/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.OwnForceSharedMixed
import LeanObjectModelTests.OutcomeGuard

/-!
# `mixedRunApplyPrivate`'s outcome guard is needed, at a reachable walk finish

`OutcomeGuard.lean`'s counterexample on the mixed path: the guard on
`ThunkForceShared.mixedRunApplyPrivate`'s continuation (`ResultPrivate`
asked only at the outcome `happ` selects) is needed at a walk finish
reached by the model's steps, not only at a state assumed to meet the
premises.

The heap: an unforced single-threaded thunk `T` (`0x40`, count 1, the
caller's frame's reference) whose multi-threaded closure `F` (`0x80`,
count `-2`) is `OutcomeGuard`'s (`gSpec`'s code, of one argument,
capturing nothing); the caller's unshared constructor `Y` (`0xC0`,
count 1, the frame's reference) with the one field `q` (`0x100`, count
1). `T` and `q` protected (`Q`). The claim of `T`, then the call's own
`lean_mark_mt` of `T` with `T` unprotected (start, one iteration, finish,
as `OwnForceSharedMixed`'s), a `ShareWalk` to `m₃`; `T` protected again
there (`ShareWalk.protect`). The walk marks `T` alone: `Y` and `q` are
not reached from `T`, and stay unshared.

At `m₃`, `F`'s application has `gSpec`'s two outcomes: `lean_box(0)`
(`happ`) and `Y` retained (`happ₂`). The unguarded `ApplyDom` at `m₃` is
false (`unguarded_false`, `ApplyDom.unguarded_false_of_field`: `Y`'s
`MarkSet` holds `q`, of `Q`), the guarded one holds (`OutcomeGuard.hdomAt`),
and `mixedRunApplyPrivate` applies with `happ` (the last example).

`F` is `OutcomeGuard`'s closure rather than `OwnForceSharedMixed`'s
(which captures a `K` its code returns), so that `gSpec`, its legality
(`OutcomeGuard.gLegal`) and the guarded domain are shared; with `K`
captured, the execution returning `Y` would have to drop `K`, and the
domain be proved again. The heap and walk lemmas
are `OwnForceSharedMixed`'s, restated on this heap: each is decided on
the concrete list of objects, and the protected set differs (`q` is of
`Q` but `T` throughout the walk), so the discipline statements are not
those of `OwnForceSharedMixed`'s at a smaller heap.
-/

namespace LeanObjectModelTests.OutcomeGuardMixed

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OutcomeGuard (F fHdr Y Qo gSpec gSpecs nil_view entry_held argRefs_box)
open LeanObjectModelTests.OwnForceSharedMixed (not_reach)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The heap -/

def tHdr : ObjHdr := ⟨1, 24, 0, Layout.tagThunk⟩
def T : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F), (0xC0, Y), (0x100, Qo)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 24), (0xC0, 16), (0x100, 8)]⟩

def rd : ByteReader := readerOf l

/-- The threads' references: one to `T` and one to `Y`, the caller's
frame's; one to `F`, another thread's. -/
def held : Nat → Nat := heldOf [(0x40, 1), (0x80, 1), (0xC0, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1), (0xC0, 1)]

/-- The protected objects: `T`, lent by the caller, and `q`. -/
def Q : Nat → Prop := fun a => a = 0x40 ∨ a = 0x100

/-- The protected objects of the marking steps (`T` unprotected for the
walk's span): `q`. -/
def Qt : Nat → Prop := fun a => Q a ∧ a ≠ 0x40

def σ : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem wf : V.WF A rd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

theorem caller_le (q : Nat) : caller q ≤ held q := by
  by_cases e : q = 0x40
  · subst e; decide
  by_cases e' : q = 0xC0
  · subst e'; decide
  · simp [caller, heldOf, List.lookup, beq_false_of_ne e, beq_false_of_ne e']

/-- An address no object of the heap refers to is reached only as a root. -/
theorem no_edge {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} {x : Nat}
    (hH : ∀ c o, H c = some o → o.2.refs.count x = 0) (hr : ¬ roots x) :
    ¬ OwnedReach H L P roots x := fun h => by
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ => rw [hH _ _ hy] at hlt; exact Nat.not_lt_zero _ hlt

theorem l_refs {c : Nat} {o : Obj} (h : LeanHeap.ofList l c = some o) :
    (c = 0x40 ∧ o = T) ∨ (c = 0x80 ∧ o = F) ∨ (c = 0xC0 ∧ o = Y) ∨ (c = 0x100 ∧ o = Qo) := by
  simp only [l, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr (.inl ⟨by simpa using he, rfl⟩))
      · split at h
        · next he => cases h; exact .inr (.inr (.inr ⟨by simpa using he, rfl⟩))
        · cases h

/-- No object refers to `T` or to `Y`. -/
theorem l_count {c : Nat} {o : Obj} (h : LeanHeap.ofList l c = some o) :
    o.2.refs.count 0x40 = 0 ∧ o.2.refs.count 0xC0 = 0 := by
  rcases l_refs h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

/-- What owning edges reach of `q` is a root, or reached from `Y`, a
root: `Y` alone has an edge to `q`, and none has one to `Y`. -/
theorem reach_q {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    (hH : ∀ c o, H c = some o → (c = 0xC0 ∧ o = Y) ∨ o.2.refs.count 0x100 = 0)
    (hY : ∀ c o, H c = some o → o.2.refs.count 0xC0 = 0)
    (h : OwnedReach H L P roots 0x100) : roots 0x100 ∨ roots 0xC0 := by
  cases h with
  | root h => exact .inl h
  | @edge y _ o hy ho hlt _ =>
    rcases hH _ _ ho with ⟨rfl, -⟩ | h0
    · cases hy with
      | root h => exact .inr h
      | edge _ hz hlt' _ => rw [hY _ _ hz] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
    · rw [h0] at hlt; exact absurd hlt (Nat.not_lt_zero _)

theorem l_q {c : Nat} {o : Obj} (h : LeanHeap.ofList l c = some o) :
    (c = 0xC0 ∧ o = Y) ∨ o.2.refs.count 0x100 = 0 := by
  rcases l_refs h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · exact .inr (by decide)
  · exact .inr (by decide)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (by decide)

theorem disc : Discipline Q caller σ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl
    · rw [show σ.g.V.heap 0x40 = some T from rfl] at hx; cases hx; exact absurd hrc (by decide)
    · rw [show σ.g.V.heap 0x100 = some Qo from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha _ _ := by
    rcases ha with rfl | rfl
    · refine ⟨no_edge (fun _ _ h => (l_count h).1) ?_, no_edge (fun _ _ h => (l_count h).1) ?_⟩
      · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · rw [show σ.g.V.heap 0x40 = some T from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
      · intro h; cases h
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases reach_q (fun _ _ h => l_q h) (fun _ _ h => (l_count h).2) h with
          (h | ⟨⟨o', ho', h0⟩, -⟩) | (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · rw [show σ.g.V.heap 0x100 = some Qo from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
        · exact absurd h (by decide)
        · rw [show σ.g.V.heap 0xC0 = some Y from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
      · rcases reach_q (fun _ _ h => l_q h) (fun _ _ h => (l_count h).2) h with h | h <;> cases h
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil rfl fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem laid : σ.Laid A caller := wf.laid.laidOff

theorem toks : σ.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [σ, V] at hb

/-! ## The claim -/

def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

theorem hw₁ : WritesOnly rd rd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hz₁ : WordAt rd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

def σ₁ : RunState := σ.thunkClaim 0x40 tHdr 24 0x80 rd₁

theorem hQ₀ : ∀ a, Qt a → Q a := fun _ h => h.1

theorem hM : ∀ a, Q a → ¬ Qt a → 0 < caller a := fun a hq hn => by
  have e : a = 0x40 := Classical.byContradiction fun e => hn ⟨hq, e⟩
  subst e; decide

theorem claim : OwnStepM A [] Qt Q caller (fun _ => 0) (argRefs [0x80]) σ σ₁ :=
  OwnStepM.thunkClaim (A := A) (Qm := Q) σ disc laid (.inl rfl) (by decide) rfl (by decide) (by decide)
    hw₁ hz₁ (GState.callIdle_nil rfl)

theorem discQ₁ : Discipline Q caller σ₁ := (claim.discipline_mut hQ₀ hM disc).2.1

theorem disc₁ : Discipline Qt caller σ₁ := discQ₁.mono hQ₀

theorem laid₁ : σ₁.Laid A caller := claim.laid (disc.mono hQ₀) laid

theorem toks₁ : σ₁.g.TokensOK := claim.tokens laid toks

def T₁ : Obj := (tHdr, .sealed .thunk 24 [0, 0])

theorem σ₁_T : σ₁.g.V.heap 0x40 = some T₁ := AllocView.setThunk_heap_self _ _ _ _ _ _

theorem wf₁ : σ₁.g.V.WF A rd₁ := wf.clearThunkSlot rfl hw₁ hz₁

theorem heap₁ {c : Nat} {o : Obj} (h : σ₁.g.V.heap c = some o) : (c = 0x40 ∧ o = T₁) ∨ (c, o) ∈ l := by
  change (if c = 0x40 then some T₁ else LeanHeap.ofList l c) = some o at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · exact .inr (mem_of_lookup h)

/-- After the claim, nothing refers to `T`. -/
theorem unreached_T {L : List InFlight} {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach σ₁.g.V.heap L (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ l, p.2.2.refs.count 0x40 = 0 := by decide
  refine no_edge (fun c o h => ?_) hr
  rcases heap₁ h with ⟨-, rfl⟩ | hm
  · decide
  · exact key _ hm

/-! ## The call's own `lean_mark_mt` of `T` -/

def r0 : Marking := ⟨0x40, [0x40], [0x40], markWorklistInline, [], [], false, caller, true, none⟩

def tw1 : MarkWalk := T₁.2.markPushList.foldl MarkWalk.push
  ⟨σ₁.g.V.heap.setRc 0x40 (markMtRc T₁.1.rc), [], r0.cap, r0.reqs, r0.done ++ [0x40]⟩

def r1 : Marking := { r0 with todo := tw1.todo, cap := tw1.cap, reqs := tw1.reqs, done := tw1.done }

def m₁ : RunState :=
  ⟨⟨σ₁.g.V, rd₁, σ₁.g.held, [], [], [], [], [], [r0], []⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok, σ₁.callWin⟩

def V₂ : AllocView := { σ₁.g.V with heap := σ₁.g.V.heap.markRc [0x40] markMtRc }

def rd₂ : ByteReader := writeBytes rd₁ 0x40 (rcBytes (markMtRc 1))

/-- The live objects after the claim. -/
def S : List Nat := [0x40, 0x80, 0xC0, 0x100]

def m₂ : RunState :=
  ⟨⟨V₂, rd₂, σ₁.g.held, [] ++ markResetLedger σ₁.g.V.heap S σ₁.g.held [] (tw1.done.drop r0.done.length),
      [], [], [], [], [r1], []⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok, σ₁.callWin⟩

def m₃ : RunState :=
  ⟨⟨V₂, rd₂, σ₁.g.held, m₂.g.L, [], [], [], [], [], []⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok, σ₁.callWin⟩

def tHdr₂ : ObjHdr := ⟨-1, 24, 0, Layout.tagThunk⟩

theorem done_drop : tw1.done.drop r0.done.length = [0x40] := by decide

theorem m₂_L : m₂.g.L = [] := by
  show [] ++ markResetLedger σ₁.g.V.heap S σ₁.g.held [] (tw1.done.drop r0.done.length) = []
  rw [List.nil_append, done_drop]
  exact markResetLedger_eq_nil fun c hc o ho => by
    rw [List.mem_singleton] at hc
    subst hc; rw [σ₁_T] at ho; cases ho; decide

theorem markSet₁ : MarkSet isUnshared σ₁.g.V.heap 0x40 [0x40] where
  nodup := by decide
  sound := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact .root σ₁_T (by decide)
  root := fun _ _ _ => List.mem_singleton_self _
  closed := fun c hc o ho b hb => by
    simp only [List.mem_singleton] at hc; subst hc
    rw [σ₁_T] at ho; cases ho; simp [T₁, ObjBody.refs] at hb

theorem pre₁ : MarkPre isUnshared 0x40 σ₁.g.V := by
  refine ⟨.inr (by simp [LeanHeap.Live, σ₁_T]), fun M _ c _ o ho sz fs => ?_⟩
  rcases heap₁ ho with ⟨-, rfl⟩ | hm
  · simp [T₁]
  · have key : ∀ p ∈ l, ∀ sz fs, p.2.2 ≠ .sealed .external sz fs := by
      intro p hp sz fs; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [T, F, Y, Qo]
    exact key _ hm sz fs

theorem split₁ : MarkSplit A Qt σ₁.g m₁.g :=
  .start (parked := caller) (byCall := true) σ₁_T (by decide) (show 0 < caller 0x40 by decide) markSet₁
    pre₁
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      refine ⟨fun h => h.2 rfl, List.not_mem_nil, GState.not_reserved_nil rfl _,
        unreached_T ?_, not_reach fun _ h => List.not_mem_nil h⟩
      rintro (h | ⟨⟨o, ho, h0⟩, -⟩)
      · exact absurd h (by decide)
      · change σ₁.g.V.heap 0x40 = some o at ho
        rw [σ₁_T] at ho; cases ho; exact absurd h0 (by decide))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (wf₁.countWordAt σ₁_T) rfl

theorem hst : MarkStep isUnshared markMtRc (r0.walk σ₁.g.V.heap) tw1 :=
  .mark (x := 0x40) (rest := []) (o := T₁) rfl (by decide) σ₁_T (by decide)

theorem support₁ : Support σ₁.g.V.heap S := by
  refine ⟨by decide, fun a ha => ?_⟩
  cases h : σ₁.g.V.heap a with
  | none => rw [h] at ha; cases ha
  | some o =>
    rcases heap₁ h with ⟨rfl, -⟩ | hm
    · decide
    · have key : ∀ p ∈ l, p.1 ∈ S := by decide
      exact key _ hm

theorem writes₂ : MarkWrites [0x40] markMtRc σ₁.g.V rd₁ V₂ rd₂ := by
  refine ⟨rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · have := hx 0x40 (List.mem_singleton_self _)
    exact writeBytes_writesOnly rd₁ 0x40 _ x (by simp [rcBytes]; omega)
  · simp only [List.mem_singleton] at hc; subst hc
    rw [σ₁_T] at ho; cases ho; exact writeBytes_bytesAt _ _ _

theorem wf₂ : V₂.WF A rd₂ :=
  wf₁.markWrites (by simp [LeanHeap.Live, σ₁_T])
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [σ₁_T] at ho; cases ho; unfold RcRange; decide)
    writes₂

theorem V₂_T : V₂.heap 0x40 = some (tHdr₂, .sealed .thunk 24 [0, 0]) := by
  show σ₁.g.V.heap.markRc [0x40] markMtRc 0x40 = _
  simp only [LeanHeap.markRc, List.mem_singleton, ↓reduceIte, σ₁_T, Option.map_some]
  rfl

theorem split₂ : MarkSplit A Qt m₁.g m₂.g :=
  .step (i := 0) (r := r0) (S := S) (by rfl) (by rfl) (by rfl) hst (fun _ => ⟨List.not_mem_nil, wf₁.countWordAt σ₁_T⟩)
    (fun y hy => by
      rw [done_drop, List.mem_singleton] at hy; subst hy
      exact ⟨List.mem_singleton_self _, fun h => h.2 rfl, fun o ho => ⟨wf₁.1.objAt ho, fun _ => rfl⟩⟩)
    support₁ (by rw [done_drop]; exact writes₂) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl)

theorem split₃ : MarkSplit A Qt m₂.g m₃.g :=
  .finish (i := 0) (r := r1) (by rfl) (by rfl) (by decide)
    (fun m hm => by
      rw [show r1.done = [0x40] by decide, List.mem_singleton] at hm
      subst hm
      refine ⟨_, V₂_T, wf₂.1.objAt V₂_T, fun _ => by rw [m₂_L]; rfl, fun b hb => ?_⟩
      simp [ObjBody.refs] at hb)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
      fun h => absurd h (GState.not_marked_nil rfl x))
    (by decide) (by rfl)

theorem calls_le (q : Nat) : caller q ≤ σ₁.mine q + caller q := Nat.le_add_left _ _

theorem walk₁ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) σ₁ m₁ :=
  .walk split₁ rfl
    (fun r hr _ => by
      change r ∈ ([] : List Marking) ++ [r0] at hr
      simp only [List.nil_append, List.mem_singleton] at hr
      subst hr; exact ⟨rfl, calls_le⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem walk₂ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) m₁ m₂ :=
  .walk split₂ rfl
    (fun r hr _ => by
      change r ∈ [r0] ++ [r1] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, calls_le⟩
      · exact ⟨rfl, calls_le⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem walk₃ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) m₂ m₃ :=
  .walk split₃ rfl
    (fun r hr _ => by
      change r ∈ [r1] ++ ([] : List Marking) at hr
      simp only [List.append_nil, List.mem_singleton] at hr
      subst hr; exact ⟨rfl, calls_le⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem m₁_busy : ¬ m₁.g.CallIdle :=
  fun h => absurd (h r0 (show r0 ∈ m₁.g.marks from List.mem_singleton_self _)) (by decide)

theorem m₂_busy : ¬ m₂.g.CallIdle :=
  fun h => absurd (h r1 (show r1 ∈ m₂.g.marks from List.mem_singleton_self _)) (by decide)

/-- **The call's own walk of `T` shares it** (an empty prefix, `T`
protected; the walk's start, iteration and finish with `T` unprotected,
the call's record reserving `T`). -/
theorem share : ThunkForceShared.ShareWalk A [] Q caller 0x40 σ₁ m₃ :=
  ⟨_, _, _, _, _, _, _, _, σ₁, m₁, m₂, .done _, GState.callIdle_nil rfl, walk₁, m₁_busy,
    .own ⟨walk₂, m₂_busy⟩ (.done _), walk₃, GState.callIdle_nil rfl, r0, List.mem_singleton_self _,
    rfl, List.mem_singleton_self _⟩

/-- `T` protected again at the walk's finish (`ShareWalk.protect`): the
walk finish `m₃` is a state of the discipline for `Q`, laid out, with
well-formed tokens, idle. -/
theorem atWalk : Discipline Q caller m₃ ∧ m₃.Laid A caller ∧ m₃.g.TokensOK ∧ m₃.g.CallIdle :=
  (share.protect discQ₁ laid₁ toks₁ (.inl rfl) (by decide) σ₁_T (by decide)).2

/-! ## The application of `F` at the walk's finish -/

theorem m₃_F : m₃.g.V.heap 0x80 = some F := by decide

/-- The view after the release's drop of `F` (`-2` to `-1`). -/
def Vr : AllocView := { m₃.g.V with heap := m₃.g.V.heap.setRc 0x80 (-1) }

def rdr : ByteReader := writeBytes rd₂ 0x80 (rcBytes (-1))

theorem hdecF : DecRef 0x80 m₃.g.V rd₂ (.ok (Vr, rdr)) := by
  refine ⟨_, m₃_F, ?_⟩
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, m₃_F, rfl, fun x hx => writeBytes_writesOnly _ 0x80 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem hrel : ReleaseClosure 0x80 m₃.g.V rd₂ Vr rdr :=
  ⟨fHdr, 0x1000, 1, [], m₃_F, by
    rw [iteF (show ¬ fHdr.rc = 1 by decide)]
    have e : (ObjBody.closure 0x1000 1 []).refs = [] := by decide
    rw [e]
    exact ⟨m₃.g.V, rd₂, ⟨nil_view _, fun _ _ => rfl, fun c o _ hne => absurd rfl hne⟩, hdecF⟩⟩

theorem Vr_Y : Vr.heap 0xC0 = some Y := by decide

/-- (ii)'s view: `Y` retained, at `2`. -/
def W₂ : AllocView := { Vr with heap := Vr.heap.setRc 0xC0 (incRefN Y.1.rc 1) }

def rdW : ByteReader := writeBytes rdr 0xC0 (rcBytes (incRefN Y.1.rc 1))

theorem W₂_Y : W₂.heap 0xC0 = some OutcomeGuard.Y₂ := by decide

theorem W₂_q : W₂.heap 0x100 = some Qo := by decide

/-- The application selecting (i): `lean_box(0)` returned. -/
theorem happ (E : RuntimeEnv A) : Apply1 gSpecs E 0x80 (box 0) m₃.g.V m₃.g.rd (.ok (box 0, Vr, rdr)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], m₃_F, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨gSpec, rfl, Vr, rdr, hrel, trivial, ⟨[], none⟩, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The application selecting (ii): `Y` retained and returned. -/
theorem happ₂ (E : RuntimeEnv A) : Apply1 gSpecs E 0x80 (box 0) m₃.g.V m₃.g.rd (.ok (0xC0, W₂, rdW)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x1000, 1, [], m₃_F, ?_⟩
  simp only [show applyCase ([] : List Nat).length 1 [box 0].length = .exact by decide]
  exact ⟨gSpec, rfl, Vr, rdr, hrel, trivial, _, .inr ⟨rfl, rfl, Y, Vr_Y, rfl, rfl, rfl⟩⟩

theorem args_le (q : Nat) : argRefs (0x80 :: [box 0]) q ≤ m₃.mine q := by
  rw [OutcomeGuard.argRefs_F]
  show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
  omega

/-- **The unguarded continuation's domain is false at the walk's finish**
(`ApplyDom.unguarded_false_of_field` at outcome (ii)): `Y`, unshared at
`W₂`, has the field `q`, of `Q`, unshared. -/
theorem unguarded_false (E : RuntimeEnv A) :
    ¬ ApplyDom A [] Q Q caller gSpecs E (ResultPrivate Q caller) 2 m₃ 0x80 [box 0] :=
  ApplyDom.unguarded_false_of_field (A := A) (happ₂ E).2 atWalk.1 atWalk.2.1 atWalk.2.2.1
    atWalk.2.2.2 args_le (by decide) W₂_Y (by decide) (by decide) W₂_q (by decide) (.inr rfl)

/-- The guarded domain at the walk's finish (`OutcomeGuard.hdomAt`). -/
theorem hdomG (E : RuntimeEnv A) : ApplyDom A [] Q Q caller gSpecs E
    (fun w u => w = box 0 → u.g.V = Vr → u.g.rd = rdr → ResultPrivate Q caller w u) 2 m₃ 0x80 [box 0] :=
  OutcomeGuard.hdomAt E m₃ m₃_F (by decide) (by rintro (h | h) <;> exact absurd h (by decide))

/-- **`ThunkForceShared.mixedRunApplyPrivate` with the two-outcome code**,
`happ` selecting (i), the guarded domain `hdomG`: `T` ends forced to
`lean_box(0)`, a mixed outcome through the walk's finish `m₃`. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = σ.mine ∧
      (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [box 0, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A [] Q caller 0x40 (box 0) σ m₃ u₀ u ∧ u₀.g.V = Vr ∧
      u₀.g.rd = rdr :=
  ThunkForceShared.mixedRunApplyPrivate (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inl rfl)
    (by decide) rfl (by decide) (by decide) hw₁ hz₁ share (fun _ => rfl) (happ E) (hdomG E)
    (fun _ => by decide)

end LeanObjectModelTests.OutcomeGuardMixed
