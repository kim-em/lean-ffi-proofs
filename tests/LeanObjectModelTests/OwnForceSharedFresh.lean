/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.OwnForceSharedWinner

/-!
# A shared thunk's winner marking a fresh result

`OwnForceSharedWinner`'s heap: the shared thunk `T` (`0x40`, count `-2`)
the caller's frame lends, protected, its closure `F` (`0x80`, count
`-2`) capturing `K` (`0x100`, multi-threaded). Here `F`'s code
(`aSpec`, at `0x2000`) allocates: `lean_alloc_object` of 16 bytes at
`0x200`, the constructor `R` written there, its publication capturing
`K`'s reference, `R` returned. The winner's forcing
(`ThunkForceShared.winnerRun_marked`): the claim of the shared `T`;
`F`'s application, the shared release (`ReleaseClosure.nestRun`) and the
code's legal run lifted to the call's own steps
(`LegalRun.liftOwn_entry`), so the application's end `u₀` is known;
the call's own `lean_mark_mt` of the fresh, unshared `R` (start, an
iteration marking `R` and pushing `K`, one skipping `K`, finish), `R`
multi-threaded at its end; the store on the shared path.
-/

namespace LeanObjectModelTests.OwnForceSharedFresh

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnForceSharedWinner

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The allocating code -/

/-- The fresh result: a constructor capturing `K`, single-threaded. -/
def R : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x100] [])

theorem R_extent : R.extent = 16 := by decide

/-- The view after the allocation of `R`'s block. -/
def aV (V : AllocView) : AllocView := { V with pending := (0x200, 16) :: V.pending }

def aRd (rd : ByteReader) : ByteReader := writeBytes rd 0x200 R.encode

def aHeld (q : Nat) : Nat := argRefs [0x100, box 0] q - R.2.refs.count q + if q = 0x200 then 1 else 0

/-- The code's observed states: the allocation, the initialization, the
publication. -/
def aS₁ (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨aV V, rd, argRefs [0x100, box 0], [(0x200, 16)], []⟩

def aS₂ (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨aV V, aRd rd, argRefs [0x100, box 0], [(0x200, 16)], []⟩

def aS₃ (V : AllocView) (rd : ByteReader) : CallState :=
  ⟨(aV V).publish 0x200 R, aRd rd, aHeld, [(0x200, 16)].erase (0x200, R.extent), []⟩

/-- A code of two arguments, the capture `K` and `lean_box(0)`, that
allocates `R` at `0x200` (where the view has room) and returns it. -/
def aSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => args = [0x100, box 0] ∧ V.Apart 0x200 16 ∧ r = 0x200 ∧
        obs = (⟨[aS₁ V rd, aS₂ V rd, aS₃ V rd], none⟩ : CallObs).toI ∧ V' = (aV V).publish 0x200 R ∧ rd' = aRd rd
    | .abort => False
  bound _ _ := 16

def aSpecs : CodeSpecs := fun fn => if fn = 0x2000 then some aSpec else none

theorem R_refs : R.2.refs = [0x100] := by decide

theorem aArgs (q : Nat) : argRefs [0x100, box 0] q = single 0x100 q := by
  rw [argRefs_cons_obj (by decide), argRefs_cons_scalar (box_isScalar 0)]
  simp [argRefs]

theorem aHeld_eq : aHeld = resultRefs 0x200 := by
  funext q
  simp only [aHeld, R_refs, aArgs, resultRefs, single]
  by_cases h1 : q = 0x100
  · subst h1; simp [IsScalar]
  · by_cases h2 : q = 0x200
    · subst h2; simp [IsScalar]
    · simp [h1, h2, List.count_singleton]

/-- The code's legal run from its entry. -/
theorem aRun (V : AllocView) (rd : ByteReader) (hap : V.Apart 0x200 16) :
    LegalRun (.anyRoom A) aSpec.globals (CallState.entry [0x100, box 0] V rd)
      [aS₁ V rd, aS₂ V rd, aS₃ V rd] (aS₃ V rd) := by
  have hok : ObjAddrOK A 0x200 16 := by decide
  have hlen : R.encode.length = 16 := by decide
  refine .step (.alloc (by unfold Packable; decide) (by decide) (by decide)
    ⟨by decide, by decide, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .step (.init (p := 0x200) (n := 16) (q := 0x200) (m := R.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by omega) (writeBytes_writesOnly rd 0x200 _)) <|
    .step (.publish (p := 0x200) (o := R) (by rw [R_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [R_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl trivial
      (fun objs sc h x h1 h2 => by
        cases h; simp only [R_extent, Layout.ctorObjsOff, List.length_cons, List.length_nil] at h1 h2
        omega)
      (by simp [R]) (fun q => by
        show R.2.refs.count q ≤ argRefs [0x100, box 0] q
        rw [R_refs, aArgs]
        by_cases h : q = 0x100
        · subst h; simp [single]
        · simp [single, h, Ne.symm h])) <| .refl _

/-- `aSpec` is legal at every entry: its run is `aRun`, ending holding
the result's reference alone, its one request of 16 bytes within its
bound. -/
theorem aLegal {args : List Nat} {V : AllocView} {rd : ByteReader} :
    aSpec.Legal (.anyRoom A) args V rd := by
  intro obs out hx
  match out, hx with
  | .ok (r, V', rd'), ⟨hargs, hap, hr, hobs, hV', hrd'⟩ =>
    subst hargs hr hobs hV' hrd'
    refine ⟨CallPost.sCallPost ⟨by decide, rfl, _, aRun V rd hap, rfl, rfl, aHeld_eq,
      by simp [aS₃, R_extent], rfl⟩, ?_⟩
    rw [CallObs.toI_demand]
    simp [CallObs.demand, CallObs.requests, CallState.grants, CallState.grant, CallState.entry,
      aS₁, aS₂, aS₃, align8, aSpec, R_extent]

/-! ## `F`'s application, the code allocating -/

/-- The objects after the release: `T` claimed, `F` at `-1`, `K` at `-2`. -/
theorem Vr_heap {a : Nat} {o : Obj} (h : Vr.heap a = some o) :
    (a = 0x40 ∧ o = (tHdr, .sealed .thunk 24 [0, 0])) ∨ (a = 0x80 ∧ o = F₁) ∨
      (a = 0x100 ∧ o = K₂) := by
  by_cases h1 : a = 0x40
  · subst h1; rw [Vr_T] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  by_cases h2 : a = 0x80
  · subst h2; rw [Vr_F] at h; exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  by_cases h3 : a = 0x100
  · subst h3; rw [Vr_K] at h; exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  exfalso
  have : Vr.heap a = none := by
    simp [Vr, VI, σ₁, σ, V, RunState.thunkClaim, AllocView.setThunk, LeanHeap.setRc, LeanHeap.set,
      LeanHeap.ofList, l, List.lookup, h1, h2]
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
  rw [this] at h; cases h

theorem Vr_apart : Vr.Apart 0x200 16 := by
  refine ⟨fun a o h => ?_, fun b hb => by simp [Vr, VI, σ₁, σ, V, RunState.thunkClaim,
    AllocView.setThunk] at hb, fun b hb => ?_⟩
  · rcases Vr_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · simp only [Vr, VI, σ₁, σ, V, RunState.thunkClaim, AllocView.setThunk, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide

/-- The application's result: `R` published at `0x200`. -/
def V₂ : AllocView := (aV Vr).publish 0x200 R

def rd₂ : ByteReader := aRd rdr

/-- **`F` applied to `lean_box(0)` by its contract returns the fresh
`R`** (`Apply1`): the shared release, then `aSpec`'s execution. -/
theorem happA : Apply1 aSpecs (.anyRoom A) 0x80 (box 0) σ₁.g.V rd₁ (.ok (0x200, V₂, rd₂)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], σ₁_F, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨aSpec, rfl, Vr, rdr, hrel, trivial, _, rfl, Vr_apart, rfl, rfl, rfl, rfl⟩

/-- The references the code is called with: `K`'s and `lean_box(0)`. -/
def a₁ : Nat → Nat := argRefs ([0x100] ++ [box 0])

/-- The state at which the code is called, after the release. -/
def s₁ : RunState :=
  ⟨⟨Vr, rdr, fun q => σ₁.g.held q + argRefs [0x100] q - single 0x80 q, σ₁.g.L ++ [], σ₁.g.D,
      σ₁.g.dels, σ₁.g.raw, σ₁.g.resv, σ₁.g.marks, σ₁.g.pend⟩,
    fun q => σ₁.mine q + argRefs [0x100] q - single 0x80 q, σ₁.mineTok, σ₁.hfTok, σ₁.callWin⟩

/-- The release records no skip: `K`'s increment is of a
multi-threaded count, `F`'s drop changes its count and deletes
nothing. -/
theorem relEntry {s : RunState} (h : ReleaseEntry σ₁ 0x80 [0x100] Vr rdr s) : s = s₁ := by
  obtain ⟨-, -, Kr, ⟨o, ho, -, hn⟩, rfl⟩ := h
  rw [σ₁_F] at ho; cases ho
  obtain ⟨L₂, hK, hD⟩ := hn (by decide)
  have hL₂ : L₂ = [] := by
    rcases hD with ⟨o, o', ho, ho', hL⟩ | ⟨Fs, hF, -, -⟩
    · have hFo : (σ₁.g.V.heap.incEach F.2.refs) 0x80 = some F := by decide
      rw [hFo] at ho; cases ho
      rw [Vr_F] at ho'; cases ho'
      rw [hL]; decide
    · have h0 : (0x80 : Nat) ∈ Fs := List.mem_of_mem_head? hF.head
      have := hF.freed _ h0
      rw [Vr_F] at this; cases this
  have hI : incEachList σ₁.g.V.heap F.2.refs = [] := by decide
  rw [hK, hI, hL₂]
  rfl

/-- The code's entry. -/
def κ : RunState := s₁.callee a₁

/-- What the code reads is `K` alone, a leaf. -/
theorem κ_reads {c : Nat}
    (hc : Reachable Vr.heap (fun q => 0 < argRefs [0x100, box 0] q ∨ aSpec.globals q) c) :
    c = 0x100 :=
  hc.lift (P := (· = 0x100))
    (fun q hq => hq.elim (fun h => by
      rw [aArgs] at h; simp only [single] at h; split at h <;> first | assumption | omega)
      fun h => h.elim)
    fun a o b hao hb e => by subst e; rw [Vr_K] at hao; cases hao; cases hb

/-- The code's entry conditions (`LiftEntry`): no ledger entry, `K`
allocator-backed, unprotected. -/
theorem κ_entry : LiftEntry A Q (s₁.calleeHf caller a₁) aSpec.globals κ [0x100, box 0] := by
  refine ⟨CallReads.nil,
    fun c hc o ho _ => ?_, fun g hg => hg.elim, fun c hc hq o ho => ?_, fun c o ho => ?_⟩
  · obtain rfl := κ_reads hc
    change Vr.heap 0x100 = some o at ho
    rw [Vr_K] at ho; cases ho
    exact ⟨⟨8, by decide⟩, by unfold Packable; decide⟩
  · obtain rfl := κ_reads hc
    rcases hq with h | h
    · exact h.elim
    · exact absurd h (by decide)
  · change Vr.heap c = some o at ho
    rcases Vr_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (unfold RcRange; decide)

/-- The application's end, seen from the caller, for the code's skips
`K'`. -/
def u₀ (K' : List InFlight) : RunState := s₁.resume a₁ (κ.lift K' (aS₃ Vr rdr))

/-- **`F`'s application as one run of the caller's** from the claim:
the release's own steps, then the code's legal run (allocation,
initialization, publication) lifted to own steps from its entry, the
caller holding the result at its end. -/
theorem appRun : ∃ (K' : List InFlight) (c p : Nat → Nat),
    GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) c p σ₁ (u₀ K') := by
  have hargs₁ : ∀ q, argRefs [box 0] q + single 0x80 q ≤ σ₁.mine q := fun q => by
    show argRefs [box 0] q + single 0x80 q ≤ 0 + argRefs [0x80] q
    rw [LeanObjectModel.argRefs_singleton (box 0), LeanObjectModel.argRefs_singleton 0x80]
    simp [resultRefs, single, IsScalar, box]
  obtain ⟨s, hRE, -, -, -, -, -, hidle₁, -, -, hr₁, hdc, hlc, hk⟩ :=
    ReleaseClosure.nestRun (A := A) σ₁ hrel σ₁_F disc₁ (fun _ h => h) (fun _ h h' => absurd h h')
      laid₁ (GState.callIdle_nil rfl) hargs₁ (fun h => absurd h (by decide))
      (fun _ => ⟨fun w hw hq => by
          rw [fRefs, List.mem_singleton] at hw; subst hw
          rcases hq with h | h
          · exact h.elim
          · exact absurd h (by decide),
        fun _ => by decide, fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩)
  obtain rfl := relEntry hRE
  obtain ⟨K', -, c, p, hcode⟩ :=
    (aRun Vr rdr Vr_apart).liftOwn_entry (Ψ := [(Q, caller)]) (κ := κ) (Q := Q) (hf := s₁.calleeHf caller a₁) hdc hlc
      (hr₁.tokensMut disc₁ (fun _ h => h) (fun _ h h' => absurd h h') laid₁ toks₁) hidle₁ rfl
      (fun _ h => h) (fun _ => κ_entry)
  exact ⟨K', _, _, (hk (hcode (Qm := Q) (env := OtherStep A [(Q, caller)] Q (s₁.calleeHf caller a₁)))).1.of_above⟩

/-! ## The application's end -/

theorem V₂_heap {a : Nat} {o : Obj} (h : V₂.heap a = some o) :
    (a = 0x200 ∧ o = R) ∨ Vr.heap a = some o := by
  by_cases e : a = 0x200
  · subst e; simp [V₂, AllocView.publish] at h; exact .inl ⟨rfl, h.symm⟩
  · simp only [V₂, AllocView.publish, e, ↓reduceIte, aV] at h; exact .inr h

theorem V₂_R : V₂.heap 0x200 = some R := by simp [V₂, AllocView.publish]

theorem V₂_K : V₂.heap 0x100 = some K₂ := by
  simp only [V₂, AllocView.publish, show (0x100 : Nat) ≠ 0x200 by decide, ↓reduceIte, aV]; exact Vr_K

/-- No object of the application's end refers to `R`. -/
theorem V₂_noRef {a : Nat} {o : Obj} (h : V₂.heap a = some o) : o.2.refs.count 0x200 = 0 := by
  rcases V₂_heap h with ⟨-, rfl⟩ | h
  · decide
  · rcases Vr_heap h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

theorem u₀_mine (K' : List InFlight) : (u₀ K').mine = resultRefs 0x200 := by
  funext q
  show aHeld q + ((0 + argRefs [0x80] q + argRefs [0x100] q - single 0x80 q) - a₁ q) = _
  rw [aHeld_eq]
  show resultRefs 0x200 q + ((0 + argRefs [0x80] q + argRefs [0x100] q - single 0x80 q) -
    argRefs [0x100, box 0] q) = _
  rw [aArgs, LeanObjectModel.argRefs_singleton 0x80, LeanObjectModel.argRefs_singleton 0x100]
  simp only [resultRefs, single, IsScalar]
  by_cases h1 : q = 0x80
  · subst h1; simp
  · by_cases h2 : q = 0x100
    · subst h2; simp
    · simp [h1, h2]

theorem u₀_held (K' : List InFlight) : (u₀ K').g.held 0x200 = 1 := by
  show σ₁.g.held 0x200 + argRefs [0x100] 0x200 - single 0x80 0x200 - a₁ 0x200 + aHeld 0x200 = 1
  rw [show aHeld 0x200 = 1 from congrFun aHeld_eq 0x200 |>.trans (by simp [resultRefs, IsScalar])]
  decide

/-! ## The call's own `lean_mark_mt` of the fresh `R` -/

def H₀ : LeanHeap := V₂.heap

/-- The record the start appends: rooted at `R`, reserving `R`, the
call's, parking the call's reference to its result. -/
def r0 : Marking := ⟨0x200, [0x200], [0x200], markWorklistInline, [], [], false, resultRefs 0x200, true, none⟩

def n₁ (K' : List InFlight) : RunState := { u₀ K' with g := { (u₀ K').g with marks := [r0] } }

/-- The walk after `R`'s iteration: `R` marked, `K` pushed. -/
def tw1 : MarkWalk := R.2.markPushList.foldl MarkWalk.push
  ⟨H₀.setRc 0x200 (markMtRc R.1.rc), [], r0.cap, r0.reqs, r0.done ++ [0x200]⟩

def wr1 : Marking := { r0 with todo := tw1.todo, cap := tw1.cap, reqs := tw1.reqs, done := tw1.done }

def W₂ : AllocView := { V₂ with heap := H₀.markRc [0x200] markMtRc }

def rdW : ByteReader := writeBytes rd₂ 0x200 (rcBytes (markMtRc 1))

def S : List Nat := [0x40, 0x80, 0x100, 0x200]

def L₂ (K' : List InFlight) : List InFlight :=
  (u₀ K').g.L ++ markResetLedger H₀ S (u₀ K').g.held (u₀ K').g.L (tw1.done.drop r0.done.length)

def n₂ (K' : List InFlight) : RunState :=
  { u₀ K' with g := { (u₀ K').g with V := W₂, rd := rdW, L := L₂ K', marks := [wr1] } }

/-- The walk after `K`'s iteration: popped and skipped, multi-threaded. -/
def tw2 : MarkWalk := { wr1.walk W₂.heap with todo := [] }

def wr2 : Marking := { wr1 with todo := tw2.todo, cap := tw2.cap, reqs := tw2.reqs, done := tw2.done }

def L₃ (K' : List InFlight) : List InFlight :=
  (n₂ K').g.L ++ markResetLedger W₂.heap S (n₂ K').g.held (n₂ K').g.L (tw2.done.drop wr1.done.length)

def n₃ (K' : List InFlight) : RunState :=
  { n₂ K' with g := { (n₂ K').g with L := L₃ K', marks := [wr2] } }

def n₄ (K' : List InFlight) : RunState := { n₃ K' with g := { (n₃ K').g with marks := [] } }

/-- `R` multi-threaded. -/
def R₂ : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x100] [])

theorem W₂_R : W₂.heap 0x200 = some R₂ := by
  show H₀.markRc [0x200] markMtRc 0x200 = _
  simp only [LeanHeap.markRc, List.mem_singleton, ↓reduceIte, H₀, V₂_R, Option.map_some]
  rfl

theorem W₂_heap {a : Nat} {o : Obj} (h : W₂.heap a = some o) : (a = 0x200 ∧ o = R₂) ∨ Vr.heap a = some o := by
  by_cases e : a = 0x200
  · subst e; rw [W₂_R] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · have : W₂.heap a = V₂.heap a := by
      show H₀.markRc [0x200] markMtRc a = _
      simp [LeanHeap.markRc, e, H₀]
    rw [this] at h
    exact .inr ((V₂_heap h).resolve_left fun h' => e h'.1)

theorem W₂_K : W₂.heap 0x100 = some K₂ := by
  show H₀.markRc [0x200] markMtRc 0x100 = _
  simp [LeanHeap.markRc, H₀, V₂_K]

theorem markSetR : MarkSet isUnshared H₀ 0x200 [0x200] where
  nodup := by decide
  sound := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact .root V₂_R (by decide)
  root := fun _ _ _ => List.mem_singleton_self _
  closed := fun c hc o ho b hb ob hob hu => by
    simp only [List.mem_singleton] at hc; subst hc
    change V₂.heap 0x200 = some o at ho
    rw [V₂_R] at ho; cases ho
    rw [R_refs, List.mem_singleton] at hb; subst hb
    change V₂.heap 0x100 = some ob at hob
    rw [V₂_K] at hob; cases hob; exact absurd hu (by decide)

theorem preR : MarkPre isUnshared 0x200 V₂ := by
  refine ⟨.inr (by simp [LeanHeap.Live, V₂_R]), fun M _ c _ o ho sz fs => ?_⟩
  rcases V₂_heap ho with ⟨-, rfl⟩ | h
  · simp [R]
  · rcases Vr_heap h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [F₁, K₂]

theorem supportV₂ : Support V₂.heap S := by
  refine ⟨by decide, fun a ha => ?_⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
  rcases V₂_heap ho with ⟨rfl, -⟩ | h
  · decide
  · rcases Vr_heap h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

theorem supportW₂ : Support W₂.heap S := by
  refine ⟨by decide, fun a ha => ?_⟩
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
  rcases W₂_heap ho with ⟨rfl, -⟩ | h
  · decide
  · rcases Vr_heap h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-! ### The walk's steps, at any skips of the code's -/

/-- An object off the deletion list the call holds a reference to is
not among a laid-out state's exceptions. -/
theorem notX {s : RunState} {a : Nat} (hD : s.g.D = []) (hm : 0 < s.mine a) :
    ¬ (a ∈ s.g.D ∨ ¬ Visible caller s a) := by
  rintro (h | h)
  · rw [hD] at h; cases h
  · exact h (.root (.inl (by omega)))

/-- `K`, shared and unmarked, is visible. -/
theorem notX_K {s : RunState} (hD : s.g.D = []) (hK : s.g.V.heap 0x100 = some K₂)
    (hnm : ¬ s.g.Marked 0x100) : ¬ (0x100 ∈ s.g.D ∨ ¬ Visible caller s 0x100) := by
  rintro (h | h)
  · rw [hD] at h; cases h
  · exact h (.root (.inr ⟨⟨K₂, hK, by decide, .inr hnm⟩, by rw [hD]; exact List.not_mem_nil⟩))

section Walk

variable (K' : List InFlight)

theorem u₀_D : (u₀ K').g.D = [] := rfl

theorem u₀_R : (u₀ K').g.V.heap 0x200 = some R := V₂_R

theorem mine_R : 0 < (u₀ K').mine 0x200 := by rw [u₀_mine]; decide

/-- What the threads reach from a reference they have not parked
excludes `R`: the call's one reference to it is parked, and no object
refers to it. -/
theorem R_unreached {H : LeanHeap} {L : List InFlight} {roots : Nat → Prop} (hr : ¬ roots 0x200)
    (hH : ∀ a o, H a = some o → o.2.refs.count 0x200 = 0) :
    ¬ OwnedReach H L (fun _ => True) roots 0x200 := by
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ => rw [hH _ _ hy] at hlt; exact Nat.not_lt_zero _ hlt

theorem not_reach {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop} (hr : ∀ r, ¬ roots r)
    {x : Nat} : ¬ OwnedReach H L P roots x := fun h => by
  induction h with
  | root h => exact hr _ h
  | edge _ _ _ _ ih => exact ih

theorem wsplit₁ (hl₀ : (u₀ K').Laid A caller) : MarkSplit A Q (u₀ K').g (n₁ K').g :=
  .start (parked := resultRefs 0x200) (byCall := true) (u₀_R K') (by decide) (by decide) markSetR preR
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      refine ⟨fun h => h.elim id (by decide), List.not_mem_nil, GState.not_reserved_nil rfl _,
        R_unreached ?_ fun a o h => V₂_noRef h, not_reach fun _ h => List.not_mem_nil h⟩
      rintro (h | ⟨⟨o, ho, h0⟩, -⟩)
      · have e : (n₁ K').g.allParked 0x200 = 1 := by
          show ([r0].map fun r => r.parked 0x200).sum = 1; decide
        rw [e, show (n₁ K').g.held 0x200 = 1 from u₀_held K'] at h; omega
      · change V₂.heap 0x200 = some o at ho
        rw [V₂_R] at ho; cases ho; exact absurd h0 (by decide))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (hl₀.countWordAt (u₀_R K') (notX rfl (mine_R K'))) rfl

theorem wst1 : MarkStep isUnshared markMtRc (r0.walk H₀) tw1 :=
  .mark (x := 0x200) (rest := []) (o := R) rfl (by decide) V₂_R (by decide)

theorem wdone₁ : tw1.done.drop r0.done.length = [0x200] := by decide

theorem L₂_eq : L₂ K' = (u₀ K').g.L := by
  show (u₀ K').g.L ++ markResetLedger H₀ S (u₀ K').g.held (u₀ K').g.L (tw1.done.drop r0.done.length) = _
  rw [wdone₁, markResetLedger_eq_nil fun c hc o ho => by
    rw [List.mem_singleton] at hc; subst hc
    change V₂.heap 0x200 = some o at ho
    rw [V₂_R] at ho; cases ho; decide, List.append_nil]

theorem wwrites₂ : MarkWrites [0x200] markMtRc V₂ rd₂ W₂ rdW := by
  refine ⟨rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · have := hx 0x200 (List.mem_singleton_self _)
    exact writeBytes_writesOnly rd₂ 0x200 _ x (by simp [rcBytes]; omega)
  · simp only [List.mem_singleton] at hc; subst hc
    rw [V₂_R] at ho; cases ho; exact writeBytes_bytesAt _ _ _

theorem wsplit₂ (hd₀ : Discipline Q caller (u₀ K')) (hl₀ : (u₀ K').Laid A caller) :
    MarkSplit A Q (n₁ K').g (n₂ K').g :=
  .step (i := 0) (r := r0) (S := S) (by rfl) (by rfl) (by rfl) wst1
    (fun _ => ⟨List.not_mem_nil, hl₀.countWordAt (u₀_R K') (notX rfl (mine_R K'))⟩)
    (fun y hy => by
      rw [wdone₁, List.mem_singleton] at hy; subst hy
      exact ⟨List.mem_singleton_self _, fun h => h.elim id (by decide), fun o ho =>
        ⟨hl₀.1.objAt ho (notX rfl (mine_R K')),
          (hd₀.held_clean (t := 0x200) (by have := mine_R K'; omega)).2.2.2⟩⟩)
    supportV₂ (by rw [wdone₁]; exact wwrites₂) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) rfl

theorem wtodo₁ : wr1.todo = [0x100] := by decide

theorem wst2 : MarkStep isUnshared markMtRc (wr1.walk W₂.heap) tw2 :=
  .skip (x := 0x100) (rest := []) wtodo₁ (.inr ⟨K₂, W₂_K, by decide⟩)

theorem wdone₂ : tw2.done.drop wr1.done.length = [] := by decide

theorem notMarked₂ : ¬ (n₂ K').g.Marked 0x100 := fun ⟨r, hr, hd⟩ => by
  simp only [n₂, List.mem_singleton] at hr; subst hr; revert hd; decide

theorem wsplit₃ (hl₂ : (n₂ K').Laid A caller) : MarkSplit A Q (n₂ K').g (n₃ K').g :=
  .step (i := 0) (r := wr1) (S := S) (by rfl) (by rfl) wtodo₁ wst2
    (fun _ => ⟨List.not_mem_nil, hl₂.countWordAt W₂_K (notX_K rfl W₂_K (notMarked₂ K'))⟩)
    (fun y hy => by rw [wdone₂] at hy; cases hy)
    supportW₂ (by
      rw [wdone₂]
      exact ⟨by rw [LeanHeap.markRc_nil]; rfl, fun _ _ => rfl, fun _ h => by cases h⟩)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) rfl

theorem L₃_eq : L₃ K' = (u₀ K').g.L := by
  show (n₂ K').g.L ++ markResetLedger W₂.heap S (n₂ K').g.held (n₂ K').g.L
    (tw2.done.drop wr1.done.length) = _
  rw [wdone₂]
  simp only [markResetLedger, List.filterMap_nil, List.append_nil]
  exact L₂_eq K'

theorem notMarked₃ : ¬ (n₃ K').g.Marked 0x100 := fun ⟨r, hr, hd⟩ => by
  simp only [n₃, List.mem_singleton] at hr; subst hr; revert hd; decide

theorem wsplit₄ (hd₀ : Discipline Q caller (u₀ K')) (hl₃ : (n₃ K').Laid A caller) :
    MarkSplit A Q (n₃ K').g (n₄ K').g :=
  .finish (i := 0) (r := wr2) (by rfl) (by rfl) (by decide)
    (fun m hm => by
      rw [show wr2.done = [0x200] by decide, List.mem_singleton] at hm
      subst hm
      refine ⟨_, W₂_R, hl₃.1.objAt W₂_R (notX rfl (mine_R K')), fun z => ?_, fun b hb => ?_⟩
      · show (L₃ K').count _ = 0
        rw [L₃_eq]
        exact (hd₀.held_clean (t := 0x200) (by have := mine_R K'; omega)).2.2.2 z
      · have : b = 0x100 := by
          have h : R₂.2.refs = [0x100] := by decide
          rw [h] at hb; exact List.mem_singleton.mp hb
        subst this
        exact .inr ⟨⟨K₂, W₂_K, by decide⟩, List.not_mem_nil, notMarked₃ K'⟩)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
      fun h => absurd h (GState.not_marked_nil rfl x))
    (by decide) rfl

theorem parked_le (q : Nat) : resultRefs 0x200 q ≤ (u₀ K').mine q + caller q := by
  rw [u₀_mine]; omega

theorem wwalk₁ (hl₀ : (u₀ K').Laid A caller) :
    OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) (u₀ K') (n₁ K') :=
  .walk (wsplit₁ K' hl₀) rfl
    (fun r hr _ => by
      change r ∈ ([] : List Marking) ++ [r0] at hr
      simp only [List.nil_append, List.mem_singleton] at hr
      subst hr; exact ⟨rfl, parked_le K'⟩)
    (by show (List.filter (fun x => x.byCall) [r0]).length ≤ 1; decide) rfl rfl rfl rfl rfl

theorem wwalk₂ (hd₀ : Discipline Q caller (u₀ K')) (hl₀ : (u₀ K').Laid A caller) :
    OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) (n₁ K') (n₂ K') :=
  .walk (wsplit₂ K' hd₀ hl₀) rfl
    (fun r hr _ => by
      change r ∈ [r0] ++ [wr1] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, parked_le K'⟩
      · exact ⟨rfl, parked_le K'⟩)
    (by show (List.filter (fun x => x.byCall) [wr1]).length ≤ 1; decide) rfl rfl rfl rfl rfl

theorem wwalk₃ (hl₂ : (n₂ K').Laid A caller) :
    OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) (n₂ K') (n₃ K') :=
  .walk (wsplit₃ K' hl₂) rfl
    (fun r hr _ => by
      change r ∈ [wr1] ++ [wr2] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, parked_le K'⟩
      · exact ⟨rfl, parked_le K'⟩)
    (by show (List.filter (fun x => x.byCall) [wr2]).length ≤ 1; decide) rfl rfl rfl rfl rfl

theorem wwalk₄ (hd₀ : Discipline Q caller (u₀ K')) (hl₃ : (n₃ K').Laid A caller) :
    OwnStep A [] Q caller (fun _ => 0) (fun _ => 0) (n₃ K') (n₄ K') :=
  .walk (wsplit₄ K' hd₀ hl₃) rfl
    (fun r hr _ => by
      change r ∈ [wr2] ++ ([] : List Marking) at hr
      simp only [List.append_nil, List.mem_singleton] at hr
      subst hr; exact ⟨rfl, parked_le K'⟩)
    (by show (List.filter (fun x => x.byCall) ([] : List Marking)).length ≤ 1; decide) rfl rfl rfl rfl rfl

theorem n_busy₁ : ¬ (n₁ K').g.CallIdle :=
  fun h => absurd (h r0 (show r0 ∈ (n₁ K').g.marks from List.mem_singleton_self _)) (by decide)

theorem n_busy₂ : ¬ (n₂ K').g.CallIdle :=
  fun h => absurd (h wr1 (show wr1 ∈ (n₂ K').g.marks from List.mem_singleton_self _)) (by decide)

theorem n_busy₃ : ¬ (n₃ K').g.CallIdle :=
  fun h => absurd (h wr2 (show wr2 ∈ (n₃ K').g.marks from List.mem_singleton_self _)) (by decide)

/-- What `R` reaches at the walk's end: itself and `K`, both shared. -/
theorem R_reach {L : List InFlight} {x : Nat} (h : OwnedReach W₂.heap L (fun _ => True) (· = 0x200) x) :
    ∃ ox, W₂.heap x = some ox ∧ isUnshared ox.1.rc = false := by
  have key : x = 0x200 ∨ x = 0x100 := by
    induction h with
    | root h => exact .inl h
    | edge _ ho hlt _ ih =>
      rcases ih with rfl | rfl
      · rw [W₂_R] at ho; cases ho
        rw [show R₂.2.refs = [0x100] by decide] at hlt
        exact .inr (Classical.byContradiction fun e => by
          rw [List.count_eq_zero_of_not_mem (l := [256]) (by simpa using e)] at hlt; omega)
      · rw [W₂_K] at ho; cases ho; simp [K₂, ObjBody.refs, ObjBody.fields] at hlt
  rcases key with rfl | rfl
  · exact ⟨R₂, W₂_R, by decide⟩
  · exact ⟨K₂, W₂_K, by decide⟩

end Walk

/-- The store's bytes: `R`'s word in `T`'s `m_value`. -/
def rd' : ByteReader := writeBytes rdW (0x40 + 8) (leBytes 8 0x200)

/-- **The winner's forcing of the shared `T`, its result fresh and
marked by the call** (`ThunkForceShared.winnerRun_marked`), its phases
those of `ThunkForceShared.Outcome`'s winner, from the same states: the
claim, from `σ` to `σ₁`; `F`'s application with the allocating code's
run, from `σ₁` to its end `u₀`, at the contract's view and bytes
(`happA`), the call holding `R`'s reference alone, `R` unshared; the
call's own `lean_mark_mt` of `R` from `u₀` (`MarkPhase`, to `v`, its
`MarkMtCall.Ret` from `u₀`'s heap, its set containing `R`); the shared
store from `v` to `u`. The whole is one run from `σ`, ending in the
discipline protecting `T`, laid out, the call holding what it held,
`T` forced to `R`, `R` multi-threaded. -/
example : ∃ (c p : Nat → Nat) (u u₀ v : RunState) (hdr₂ : ObjHdr) (oR : Obj) (M : List Nat),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x200, 0]) ∧
      (∃ c₁ p₁, OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller c₁ p₁ σ σ₁) ∧
      (∃ c₀ p₀, GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) c₀ p₀ σ₁ u₀) ∧ u₀.g.V = V₂ ∧
      u₀.g.rd = rd₂ ∧ u₀.mine = resultRefs 0x200 ∧ u₀.g.V.heap 0x200 = some R ∧
      isUnshared R.1.rc = true ∧
      ThunkForceShared.MarkPhase A [] Q caller 0x200 u₀ v ∧ 0x200 ∈ M ∧
      MarkMtCall.Ret u₀.g.V.heap 0x200 M v.g.V.heap v.g.rd ∧
      MarkMtCall.Ret u₀.g.V.heap 0x200 M u.g.V.heap u.g.rd ∧
      u = v.thunkStore 0x40 hdr₂ 24 0x200 (writeBytes v.g.rd (0x40 + 8) (leBytes 8 0x200)) ∧
      (∃ c₅ p₅, OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller c₅ p₅ v u) ∧
      u.g.V.heap 0x200 = some oR ∧ isUnshared oR.1.rc = false ∧
      Discipline Q caller u ∧ u.Laid A caller := by
  obtain ⟨K', c₂, p₂, hApp⟩ := appRun
  obtain ⟨hd₀, -⟩ := hApp.call disc₁
  have hl₀ := hApp.laid disc₁ laid₁
  have w1 := wwalk₁ K' hl₀
  have hd₁ := (w1.discipline hd₀).2.1
  have hl₁ := w1.laid hd₀ hl₀
  have w2 := wwalk₂ K' hd₀ hl₀
  have hd₂ := (w2.discipline hd₁).2.1
  have hl₂ := w2.laid hd₁ hl₁
  have w3 := wwalk₃ K' hl₂
  have hd₃ := (w3.discipline hd₂).2.1
  have hl₃ := w3.laid hd₂ hl₂
  have w4 := wwalk₄ K' hd₀ hl₃
  have hd₄ := (w4.discipline hd₃).2.1
  have hl₄ := w4.laid hd₃ hl₃
  have hroot : ∀ rec ∈ (n₁ K').g.marks, rec.byCall = true → rec.root = 0x200 := fun rec hrec _ => by
    change rec ∈ [r0] at hrec
    rw [List.mem_singleton] at hrec; subst hrec; rfl
  have hw2 : WritesOnly (n₄ K').g.rd rd' (0x40 + 8) 8 := fun x hx =>
    writeBytes_writesOnly rdW (0x40 + 8) (leBytes 8 0x200) x (by simpa using hx)
  have hpub : 0 < argRefs [0x200] 0x200 → ∀ x, OwnedReach (n₄ K').g.V.heap (n₄ K').g.L
      (fun _ => True) (· = 0x200) x → ∃ ox, (n₄ K').g.V.heap x = some ox ∧ isUnshared ox.1.rc = false :=
    fun _ x hx => R_reach hx
  have hrun : GRun (fun c p a b => OwnStep A [] Q caller c p a b ∧ ¬ b.g.CallIdle)
      (OtherStep A [] Q caller) _ _ (n₁ K') (n₃ K') :=
    .own ⟨w2, n_busy₂ K'⟩ (.own ⟨w3, n_busy₃ K'⟩ (.done _))
  obtain ⟨⟨M, ⟨rec, hrec, -, -, hres⟩, hRet⟩, c, p, hdr₂, ht2, hsh₂, hR, hm, hT, hdu, hlu, -, -⟩ :=
    ThunkForceShared.winnerRun_marked (A := A) (hdr := tHdr) (size := 24) (c := 0x80) (rd₁ := rd₁)
      σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl) (by decide) rfl (by decide) (by decide)
      hw₁ hz₁ hApp (GState.callIdle_nil rfl) w1 (n_busy₁ K') hrun w4 (GState.callIdle_nil rfl)
      hroot (fun q => by show (u₀ K').mine q = 0 + _; rw [u₀_mine]; omega)
      (fun h => absurd h (by decide)) hpub (rd' := rd') hw2 (writeBytes_bytesAt _ _ _)
  change rec ∈ [r0] at hrec
  rw [List.mem_singleton] at hrec
  subst hrec
  have hM : M = [0x200] := hres.symm
  subst hM
  -- the store, from the marking's end
  have hs3 := OwnStepM.thunkValueShared (A := A) (Ψ := []) (Qm := Q) (n₄ K') hd₄ hl₄ (by decide) ht2
    (by decide) (by decide) hsh₂ (fun q => by
      rw [LeanObjectModel.argRefs_singleton]; show _ ≤ (u₀ K').mine q; rw [u₀_mine]; exact Nat.le_refl _)
    hpub hw2 (writeBytes_bytesAt _ _ _) (GState.callIdle_nil rfl)
  have hkeep : ((n₄ K').thunkStore 0x40 hdr₂ 24 0x200 rd').g.V.heap 0x200 = W₂.heap 0x200 := by
    simp [RunState.thunkStore, AllocView.setThunk, LeanHeap.set, n₄, n₃, n₂]
  refine ⟨c, p, _, u₀ K', n₄ K', hdr₂, R₂, [0x200], hR, hm, hT, ⟨_, _, claim⟩, ⟨_, _, hApp⟩, rfl, rfl,
    u₀_mine K', u₀_R K', by decide,
    .inr ⟨_, _, _, _, _, _, _, _, _, _, u₀ K', n₁ K', n₃ K', n₄ K', .done _, w1, n_busy₁ K', hrun, w4,
      GState.callIdle_nil rfl, .done _, hroot⟩,
    List.mem_singleton_self _, hRet, ⟨hRet.1, fun c hc => ?_, fun c hc o ho => ?_⟩, rfl, ⟨_, _, hs3⟩,
    by rw [hkeep]; exact W₂_R, by decide, hdu, hlu⟩
  · rw [List.mem_singleton] at hc; subst hc
    rw [hkeep]; exact hRet.2.1 0x200 (List.mem_singleton_self _)
  · have hb := hRet.2.2 c hc o ho
    rw [List.mem_singleton] at hc; subst hc
    intro i hi
    show writeBytes rdW (0x40 + 8) (leBytes 8 0x200) (0x200 + i) = _
    rw [writeBytes_writesOnly rdW (0x40 + 8) (leBytes 8 0x200) (0x200 + i) (.inr (by simp; omega))]
    exact hb i hi

end LeanObjectModelTests.OwnForceSharedFresh
