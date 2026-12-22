/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.OwnForceSharedWinner

/-!
# The mixed path of forcing a thunk, on a small heap

Non-vacuity of `ThunkForceShared.mixedRun`, every premise discharged on
a concrete heap and bytes: a thunk unshared at its claim and shared at
its store.
- an unforced single-threaded thunk `T` (`0x40`, count 1, the caller's
  frame's reference), lent by the caller (protected, `Q`), whose
  multi-threaded closure `F` (`0x80`, count `-2`: the thunk's edge and
  another thread's reference) captures a multi-threaded `K` (`0x100`,
  count `-1`, the closure's edge), of the code that returns its capture
  (`OwnForceSharedWinner`'s);
- the claim (`OwnStepM.thunkClaim`, inside `mixedRun`), then the call's
  own `lean_mark_mt` of `T`, with `T` no longer protected (the discipline
  `Q` but `T`): its start, its one iteration (`T`'s count `1` to
  `markMtRc 1 = -1`, its slots null after the claim, nothing pushed) and
  its finish, three `OwnStepM.walk` steps, the frame's reference to `T`
  parked; the marking realizes `MarkMtCall.Ret` on `[T]`
  (`MarkMtCall.realize_ret`);
- then the application of `F` (`ApplyAux.nestRun`, the shared release:
  `K` incremented to `-2`, `F` dropped to `-1`, `K` returned);
- the publication of `K`, multi-threaded, on the shared path
  (`OwnStepM.thunkValueShared`, inside `mixedRun`): `T` ends forced to
  `K` at count `-1`, the call holding what it held, in a laid-out state
  of the discipline `Q` but `T`.

The marking is the call's own step before the application, not one of
the closure's code: a code's own marking reaches the caller's run as
its own step too (`OwnStepM.resume`), and the order of the call's own
steps between the claim and the store is not `mixedRun`'s concern.
-/

namespace LeanObjectModelTests.OwnForceSharedMixed

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnForceSharedWinner (fHdr F K F₁ K₂ kSpec kSpecs liftsReturn no_exhaust
  leaf_only fRefs hargs argRefs_F)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The heap -/

def tHdr : ObjHdr := ⟨1, 24, 0, Layout.tagThunk⟩
def T : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F), (0x100, K)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 32), (0x100, 8)]⟩

def rd : ByteReader := readerOf l

/-- The threads' references: one to `T`, the caller's frame's; one to
`F`, another thread's. -/
def held : Nat → Nat := heldOf [(0x40, 1), (0x80, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1)]

/-- The protected objects: `T`, lent by the caller. -/
def Q : Nat → Prop := fun a => a = 0x40

/-- The protected objects after the claim: none. -/
def Qt : Nat → Prop := fun a => Q a ∧ a ≠ 0x40

def σ : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False⟩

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
  · simp [caller, heldOf, List.lookup, beq_false_of_ne e]

/-- Nothing refers to `T`: no owning edge reaches it. -/
theorem not_reach_T {roots : Nat → Prop} (hr : ¬ roots 0x40) :
    ¬ OwnedReach V.heap [] (fun _ => True) roots 0x40 := by
  have key : ∀ p ∈ l, p.2.2.refs.count 0x40 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem disc : Discipline Q caller σ where
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  undercount _ _ _ _ _ h := by cases h
  retained a o ha hx hrc := by
    subst ha; rw [show σ.g.V.heap 0x40 = some T from rfl] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    subst ha
    refine ⟨not_reach_T ?_, not_reach_T ?_⟩
    · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
      · exact absurd h (by decide)
      · rw [show σ.g.V.heap 0x40 = some T from rfl] at ho'; cases ho'; exact absurd h0 (by decide)
    · intro h; cases h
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

/-- The claimed state: `T` with both slots null, `F`'s reference the call's. -/
def σ₁ : RunState := σ.thunkClaim 0x40 tHdr 24 0x80 rd₁

theorem hQ₀ : ∀ a, Qt a → Q a := fun _ h => h.1

theorem hM : ∀ a, Q a → ¬ Qt a → 0 < caller a := fun a hq _ => by
  have e : a = 0x40 := hq
  subst e; decide

theorem hkeep : ∀ a oa, Q a → a ≠ 0x40 → σ.g.V.heap a = some oa → oa.1.rc < 0 →
    ¬ OwnedReach σ.g.V.heap σ.g.L (fun _ => True) (· = 0x80) a :=
  fun _ _ ha hne _ _ => absurd ha hne

/-- The claim, its marking's protected objects `Q` (`mixedRun` takes it
so for the discipline after it). -/
theorem claim : OwnStepM A [] Qt Q caller (fun _ => 0) (argRefs [0x80]) σ σ₁ :=
  OwnStepM.thunkClaim (A := A) (Qm := Q) σ disc laid rfl (by decide) rfl (by decide) (by decide)
    hkeep hw₁ hz₁ (GState.callIdle_nil rfl)

theorem disc₁ : Discipline Qt caller σ₁ :=
  ((claim.discipline_mut hQ₀ hM disc).2.1).mono hQ₀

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
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rcases heap₁ hy with ⟨-, rfl⟩ | hm
    · simp [T₁, ObjBody.refs] at hlt
    · rw [key _ hm] at hlt; exact Nat.not_lt_zero _ hlt

/-! ## The call's own `lean_mark_mt` of `T` -/

/-- The record the start appends: rooted at `T`, reserving `T`, the
call's, parking the frame's reference. -/
def r0 : Marking := ⟨0x40, [0x40], [0x40], markWorklistInline, [], [], false, caller, true⟩

/-- The walk after its one iteration: `T` marked, nothing pushed (its
slots are null). -/
def tw1 : MarkWalk := T₁.2.markPushList.foldl MarkWalk.push
  ⟨σ₁.g.V.heap.setRc 0x40 (markMtRc T₁.1.rc), [], r0.cap, r0.reqs, r0.done ++ [0x40]⟩

def r1 : Marking := { r0 with todo := tw1.todo, cap := tw1.cap, reqs := tw1.reqs, done := tw1.done }

def m₁ : RunState :=
  ⟨⟨σ₁.g.V, rd₁, σ₁.g.held, [], [], [], [], [], [r0], []⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok⟩

def V₂ : AllocView := { σ₁.g.V with heap := σ₁.g.V.heap.markRc [0x40] markMtRc }

def rd₂ : ByteReader := writeBytes rd₁ 0x40 (rcBytes (markMtRc 1))

/-- The live objects after the claim. -/
def S : List Nat := [0x40, 0x80, 0x100]

def m₂ : RunState :=
  ⟨⟨V₂, rd₂, σ₁.g.held, [] ++ markResetLedger σ₁.g.V.heap S σ₁.g.held [] (tw1.done.drop r0.done.length),
      [], [], [], [], [r1], []⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok⟩

def m₃ : RunState :=
  ⟨⟨V₂, rd₂, σ₁.g.held, m₂.g.L, [], [], [], [], [], []⟩, σ₁.mine, σ₁.mineTok, σ₁.hfTok⟩

/-- `T` after the marking: `markMtRc 1 = -1`. -/
def tHdr₂ : ObjHdr := ⟨-1, 24, 0, Layout.tagThunk⟩

theorem markMtRc_one : markMtRc 1 = -1 := by decide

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
      rcases hp with rfl | rfl | rfl <;> simp [T, F, K]
    exact key _ hm sz fs

theorem not_reach {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} (hr : ∀ r, ¬ roots r)
    {x : Nat} : ¬ OwnedReach H L P roots x := fun h => by
  induction h with
  | root h => exact hr _ h
  | edge _ _ _ _ ih => exact ih

/-- The start: `T` unshared, unprotected after the claim, reached by no
reference the threads have not parked (the frame's, its only one, is
parked). -/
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

/-- The iteration: `T` marked, its count written. -/
theorem split₂ : MarkSplit A Qt m₁.g m₂.g :=
  .step (i := 0) (r := r0) (S := S) (by rfl) (by rfl) (by rfl) hst (fun _ => ⟨List.not_mem_nil, wf₁.countWordAt σ₁_T⟩)
    (fun y hy => by
      rw [done_drop, List.mem_singleton] at hy; subst hy
      exact ⟨List.mem_singleton_self _, fun h => h.2 rfl, fun o ho => ⟨wf₁.1.objAt ho, fun _ => rfl⟩⟩)
    support₁ (by rw [done_drop]; exact writes₂) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl)

/-- The finish: the worklist empty, `T` marked with no reference to
follow; nothing reserved or marked after it. -/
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

/-! ## The marking as the call's own steps -/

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

theorem walkRun : ∃ c p, GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ₁ m₃ :=
  ⟨_, _, .own walk₁ (.own walk₂ (.own walk₃ (.done _)))⟩

theorem disc₃ : Discipline Qt caller m₃ := (walkRun.choose_spec.choose_spec.call disc₁).1

theorem laid₃ : m₃.Laid A caller := walkRun.choose_spec.choose_spec.laid disc₁ laid₁

theorem toks₃ : m₃.g.TokensOK := walkRun.choose_spec.choose_spec.tokens disc₁ laid₁ toks₁

/-- **The call's own marking of `T` realizes `lean_mark_mt`'s return on
what it marks** (`MarkMtCall.realize_ret`): its record, of the call's,
rooted at `T`, reserving `[T]`, `T`'s count `markMtRc` of its count at
the start. -/
example : ∃ w M, (∃ r ∈ m₁.g.marks, r.byCall = true ∧ r.root = w ∧ r.res = M) ∧
    MarkMtCall.Ret σ₁.g.V.heap w M m₃.g.V.heap m₃.g.rd :=
  MarkMtCall.realize_ret (Ψ := []) disc₁ (GState.callIdle_nil rfl) walk₁
    (fun h => absurd (h r0 (show r0 ∈ m₁.g.marks from List.mem_singleton_self _)) (by decide))
    (.own ⟨walk₂, fun h => absurd (h r1 (show r1 ∈ m₂.g.marks from List.mem_singleton_self _))
      (by decide)⟩ (.done _))
    walk₃ (GState.callIdle_nil rfl)

/-! ## The application of `F`, a shared closure -/

theorem m₃_T : m₃.g.V.heap 0x40 = some (tHdr₂, .sealed .thunk 24 [0, 0]) := V₂_T

theorem m₃_F : m₃.g.V.heap 0x80 = some F := by decide

theorem m₃_K : m₃.g.V.heap 0x100 = some K := by decide

/-- The view after the release's increment of `F`'s capture `K`. -/
def VI : AllocView :=
  { m₃.g.V with heap := fun c => (m₃.g.V.heap c).map fun o =>
      ({ o.1 with rc := incIter o.1.rc ([0x100].count c) }, o.2) }

def rdI : ByteReader := writeBytes rd₂ 0x100 (rcBytes (-2))

theorem hincK : IncEach (ObjBody.closure 0x2000 2 [0x100]).refs m₃.g.V rd₂ VI rdI := by
  rw [fRefs]
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · exact writeBytes_writesOnly rd₂ 0x100 (rcBytes (-2)) x
      (by have := hx 0x100 K m₃_K (by decide); simpa [rcBytes] using this)
  · by_cases h : c = 0x100
    · subst h
      rw [m₃_K] at hc
      cases hc; exact writeBytes_bytesAt _ _ _
    · have h0 : [0x100].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hne; exact absurd rfl hne

theorem VI_F : VI.heap 0x80 = some F := by decide

/-- The view after the release's drop of `F` (`-2` to `-1`). -/
def Vr : AllocView := { VI with heap := VI.heap.setRc 0x80 (-1) }

def rdr : ByteReader := writeBytes rdI 0x80 (rcBytes (-1))

theorem hdecF : DecRef 0x80 VI rdI (.ok (Vr, rdr)) := by
  refine ⟨_, VI_F, ?_⟩
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, VI_F, rfl, fun x hx => writeBytes_writesOnly _ 0x80 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem hrel : ReleaseClosure 0x80 m₃.g.V rd₂ Vr rdr :=
  ⟨fHdr, 0x2000, 2, [0x100], m₃_F, by
    rw [iteF (show ¬ fHdr.rc = 1 by decide)]
    exact ⟨VI, rdI, hincK, hdecF⟩⟩

theorem Vr_K : Vr.heap 0x100 = some K₂ := by decide

theorem Vr_T : Vr.heap 0x40 = some (tHdr₂, .sealed .thunk 24 [0, 0]) := by decide

theorem happ (E : RuntimeEnv A) : Apply1 kSpecs E 0x80 (box 0) m₃.g.V rd₂ (.ok (0x100, Vr, rdr)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], m₃_F, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨kSpec, rfl, Vr, rdr, hrel, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

/-- The application's domain after the marking, in the discipline `Q`
but `T`: nothing protected. -/
theorem hdom (E : RuntimeEnv A) : ApplyDom A [] Qt Qt caller kSpecs E (fun _ _ => True) 2 m₃ 0x80 [box 0] := by
  simp only [ApplyDom]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [m₃_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w _ hq => (hq.2 hq.1).elim, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine liftsReturn 0x100 (by decide) (funext hargs) (fun obs out h => ?_) (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [0x100] ++ [box 0] = [r, box 0] := hg
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-! ## The mixed path -/

def rd' : ByteReader := writeBytes rdr 0x48 (leBytes 8 0x100)

/-- **The mixed path of forcing `T`** (`ThunkForceShared.mixedRun`): the
claim of the unshared `T`, protected; the call's own marking of `T`, no
longer protected, and `F`'s application, a run of the discipline `Q`
but `T`; then the publication of `K` on the shared path (`T` at `-1`,
re-read at the store). `T` ends forced to `K`, shared, the call holding
what it held, in a laid-out state of the discipline `Q` but `T`, idle. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = σ.mine ∧
      u.g.V.heap 0x40 = some (tHdr₂, .sealed .thunk 24 [0x100, 0]) ∧
      isUnshared tHdr₂.rc = false ∧ Discipline Qt caller u ∧ u.Laid A caller ∧ u.g.TokensOK ∧
      u.g.CallIdle := by
  obtain ⟨c₂, p₂, u, hrun, huV, hurd, hum, -, hui, -⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      m₃ (happ E).2 (hdom E) disc₃ laid₃ toks₃ (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  obtain ⟨_, _, hwalk⟩ := walkRun
  have hmid := hwalk.append hrun.of_above
  have hmu : ∀ q, u.mine q = σ.mine q + resultRefs 0x100 q := fun q => by
    have := hum q
    rw [argRefs_F] at this
    show u.mine q = 0 + resultRefs 0x100 q
    change u.mine q + argRefs [0x80] q = (0 + argRefs [0x80] q) + resultRefs 0x100 q at this
    omega
  have huK : u.g.V.heap 0x100 = some K₂ := by rw [huV]; exact Vr_K
  obtain ⟨c, p, hgrun, hmine, hT, hdu, hlu, htu, hiu⟩ :=
    ThunkForceShared.mixedRun (A := A) σ disc laid toks (GState.callIdle_nil rfl) rfl (by decide) rfl
      (by decide) (by decide) hkeep hw₁ hz₁ hmid hmu hui (fun h => absurd h (by decide))
      (hdr₂ := tHdr₂) (by rw [huV]; exact Vr_T) (by decide)
      (fun _ x hx => by
        obtain rfl := leaf_only huK rfl hx
        exact ⟨K₂, huK, by decide⟩)
      (rd' := rd') (by rw [hurd]; exact fun x hx => writeBytes_writesOnly rdr 0x48 _ x (by simpa using hx))
      (writeBytes_bytesAt _ _ _)
  exact ⟨c, p, _, hgrun, hmine, hT, by decide, hdu, hlu, htu, hiu⟩

end LeanObjectModelTests.OwnForceSharedMixed
