/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.OwnForceSharedWinner
import LeanObjectModelTests.OwnForceSharedMixed

/-!
# The mixed path's outcome, and a thunk the call shares then forces

Non-vacuity of `ThunkForceShared.ShareWalk.protect`,
`ThunkForceShared.mixedRunAt`, `ThunkForceShared.mixedRunApply`,
`ThunkForceShared.mixedRunApplyPrivate` and
`ThunkForceShared.shareThenWin`, every premise discharged on a concrete
heap and bytes.

The mixed path reuses `OwnForceSharedMixed`'s heap: the unshared `T`
(`0x40`, count 1, the caller's frame's reference) protected, its
closure `F` (`0x80`, count `-2`) capturing `K` (`0x100`). The claim; the
call's own `lean_mark_mt` of `T` (start, iteration, finish), `T`
unprotected for the walk's span, a `ShareWalk` with an empty prefix;
`T` protected again at the finish (`ShareWalk.protect`, `T` at
`markMtRc 1 = -1`); `F`'s application by its contract (`ApplyAux.nestRun`,
the shared release); no marking (`K` multi-threaded); the store on the
shared path. The outcome is `MixedOutcome`, the run ending in the
discipline protecting `T`.

`shareThenWin` starts at the same unforced `T`: the call's own walk of
`T` before any claim (`T`'s closure pushed and skipped, `F` shared),
then the shared path's winner from the walk's finish.
-/

namespace LeanObjectModelTests.OwnForceMixedOutcome

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.OwnForceSharedWinner (fHdr F K F₁ K₂ kSpec kSpecs liftsReturn no_exhaust release_K
  leaf_only fRefs hargs argRefs_F)
open LeanObjectModelTests.OwnForceSharedMixed

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The mixed path -/

theorem m₁_busy : ¬ m₁.g.CallIdle :=
  fun h => absurd (h r0 (show r0 ∈ m₁.g.marks from List.mem_singleton_self _)) (by decide)

theorem m₂_busy : ¬ m₂.g.CallIdle :=
  fun h => absurd (h r1 (show r1 ∈ m₂.g.marks from List.mem_singleton_self _)) (by decide)

/-- **The call's own walk of `T` shares it**: an empty prefix (`T`
protected), then the walk's start, iteration and finish with `T`
unprotected, the call's record reserving `T`. -/
theorem share : ThunkForceShared.ShareWalk A [] Q caller 0x40 σ₁ m₃ :=
  ⟨_, _, _, _, _, _, _, _, σ₁, m₁, m₂, .done _, GState.callIdle_nil rfl, walk₁, m₁_busy,
    .own ⟨walk₂, m₂_busy⟩ (.done _), walk₃, GState.callIdle_nil rfl, r0, List.mem_singleton_self _,
    rfl, List.mem_singleton_self _⟩

/-- The claimed state's discipline protecting `T`. -/
theorem discQ₁ : Discipline Q caller σ₁ := (claim.discipline_mut hQ₀ hM disc).2.1

/-- **`T` protected again at the walk's finish** (`ShareWalk.protect`):
shared (`-1`), both slots null, in the discipline for `Q` with its
premises derived. -/
example : (∃ hdr₂, m₃.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0, 0]) ∧
      isUnshared hdr₂.rc = false) ∧ Discipline Q caller m₃ ∧ m₃.Laid A caller ∧ m₃.g.TokensOK ∧
    m₃.g.CallIdle :=
  share.protect discQ₁ laid₁ toks₁ rfl (by decide) σ₁_T (by decide)

/-- The application's domain at the walk's finish, `T` protected. -/
theorem hdomQ (E : RuntimeEnv A) {P : Nat → RunState → Prop}
    (hP : ∀ u : RunState, u.g.V.heap 0x100 = some K₂ → P 0x100 u) :
    ApplyDom A [] Q Q caller kSpecs E P 2 m₃ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [m₃_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw hq => ?_, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS Vc rdc' hrel s₁ hRE => ?_⟩
  · rw [fRefs, List.mem_singleton] at hw; subst hw; exact absurd (show (0x100 : Nat) = 0x40 from hq) (by decide)
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine liftsReturn 0x100 (by decide) (funext hargs) (fun obs out h => ?_) (Nat.le_refl 0)
    (hP _ (by obtain ⟨-, -, -, -, rfl⟩ := hRE; exact release_K m₃_F m₃_K hrel))
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [0x100] ++ [box 0] = [r, box 0] := hg
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- `K`, multi-threaded at the application's end, needs no marking. -/
theorem markK (u₀ : RunState) (huV : u₀.g.V = Vr) :
    ∃ v : RunState, ThunkForceShared.MarkPhase A [] Q caller 0x100 u₀ v ∧
      (0 < argRefs [0x100] 0x100 → ∀ x, OwnedReach v.g.V.heap v.g.L (fun _ => True) (· = 0x100) x →
        ∃ ox, v.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) := by
  have huK : u₀.g.V.heap 0x100 = some K₂ := by rw [huV]; exact Vr_K
  exact ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inr ⟨K₂, huK, by decide⟩⟩, fun _ x hx => by
    obtain rfl := leaf_only huK rfl hx
    exact ⟨K₂, huK, by decide⟩⟩

/-- **The mixed path with `F`'s application by its contract**
(`ThunkForceShared.mixedRunApply`): the claim of the unshared `T`, its
sharing walk, `T` protected again, `F`'s application, the shared store.
`T` ends forced to `K`, the call holding what it held, in the
discipline protecting `T`, a mixed outcome through the walk's finish. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = σ.mine ∧
      (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x100, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A [] Q caller 0x40 0x100 σ m₃ u₀ u ∧ u₀.g.V = Vr ∧
      u₀.g.rd = rdr :=
  ThunkForceShared.mixedRunApply (A := A) σ disc laid toks (GState.callIdle_nil rfl) rfl (by decide) rfl
    (by decide) (by decide) hw₁ hz₁ share (fun _ => rfl) (happ E) (hdomQ E fun _ _ => trivial)
    (fun h => absurd h (by decide)) fun u₀ _ _ _ _ huV _ _ => markK u₀ huV

/-- **The same, the marking derived**
(`ThunkForceShared.mixedRunApplyPrivate`): no marking premise; the
application's continuation is `K`'s privacy at the selected outcome
(`K` multi-threaded at the release's view, `ResultPrivate`'s second
case). -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = σ.mine ∧
      (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x100, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A [] Q caller 0x40 0x100 σ m₃ u₀ u ∧ u₀.g.V = Vr ∧
      u₀.g.rd = rdr :=
  ThunkForceShared.mixedRunApplyPrivate (A := A) σ disc laid toks (GState.callIdle_nil rfl) rfl
    (by decide) rfl (by decide) (by decide) hw₁ hz₁ share (fun _ => rfl) (happ E)
    (hdomQ E fun _ hu _ _ _ => .inr (.inl ⟨K₂, hu, by decide⟩))
    (fun h => absurd h (by decide))

/-- **The same, the continuation only `K`'s `MarkSet` none of `Q`**
(`ThunkForceShared.mixedRunApplyDisjoint`): `K` is multi-threaded at the
selected outcome, so its `MarkSet` is empty (a `MarkReach` starts at an
unshared root); the rest of `ResultPrivate` is the discipline's
(`ResultPrivate.of_threadLocal`). -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = σ.mine ∧
      (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x100, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.MixedOutcome A [] Q caller 0x40 0x100 σ m₃ u₀ u ∧ u₀.g.V = Vr ∧
      u₀.g.rd = rdr :=
  ThunkForceShared.mixedRunApplyDisjoint (A := A) σ disc laid toks (GState.callIdle_nil rfl) rfl
    (by decide) rfl (by decide) (by decide) hw₁ hz₁ share (fun _ => rfl) (happ E)
    (hdomQ E fun _ hu _ _ _ M hM x hx => by
      have hr := hM.sound x hx
      suffices ∀ y, MarkReach isUnshared _ 0x100 y → False from (this x hr).elim
      intro y hy
      induction hy with
      | root ho hp => rw [hu] at ho; cases ho; exact absurd hp (by decide)
      | child _ _ _ _ _ ih => exact ih)
    (fun h => absurd h (by decide))

/-- **The mixed path at a given application end**
(`ThunkForceShared.mixedRunAt`): the run from the walk's finish to the
application's end built here (`ApplyAux.nestRun` from the discipline
`ShareWalk.protect` gives), then no marking and the store. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u₀ u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = σ.mine ∧
      Discipline Q caller u ∧ ThunkForceShared.MixedOutcome A [] Q caller 0x40 0x100 σ m₃ u₀ u := by
  obtain ⟨-, hd₃, hl₃, ht₃, hi₃⟩ := share.protect discQ₁ laid₁ toks₁ rfl (by decide) σ₁_T (by decide)
  obtain ⟨c₂, p₂, u₀, hrun, huV, -, hum, -, hui, -⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2 m₃ (happ E).2
      (hdomQ E (P := fun _ _ => True) fun _ _ => trivial)
      hd₃ hl₃ ht₃ hi₃ (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hmu : ∀ q, u₀.mine q = σ.mine q + resultRefs 0x100 q := fun q => by
    have := hum q
    rw [argRefs_F] at this
    show u₀.mine q = 0 + resultRefs 0x100 q
    change u₀.mine q + argRefs [0x80] q = (0 + argRefs [0x80] q) + resultRefs 0x100 q at this
    omega
  obtain ⟨v, hph, hpub⟩ := markK u₀ huV
  obtain ⟨c, p, u, hR, hm, -, hdu, -, -, -, hO⟩ :=
    ThunkForceShared.mixedRunAt (A := A) σ disc laid toks (GState.callIdle_nil rfl) rfl (by decide) rfl
      (by decide) (by decide) hw₁ hz₁ share hrun.of_above hmu hui (fun h => absurd h (by decide))
      hph hpub
  exact ⟨c, p, u₀, u, hR, hm, hdu, hO⟩

/-! ## A thunk the call shares, then forces as the winner -/

theorem σ_T : σ.g.V.heap 0x40 = some T := rfl

/-- The walk after `T`'s iteration: `T` marked, its closure `F` pushed. -/
def wt1 : MarkWalk := T.2.markPushList.foldl MarkWalk.push
  ⟨σ.g.V.heap.setRc 0x40 (markMtRc T.1.rc), [], r0.cap, r0.reqs, r0.done ++ [0x40]⟩

def wr1 : Marking := { r0 with todo := wt1.todo, cap := wt1.cap, reqs := wt1.reqs, done := wt1.done }

/-- The walk after `F`'s iteration: popped and skipped, multi-threaded. -/
def wt2 : MarkWalk := { wr1.walk (σ.g.V.heap.markRc [0x40] markMtRc) with todo := [] }

def wr2 : Marking := { wr1 with todo := wt2.todo, cap := wt2.cap, reqs := wt2.reqs, done := wt2.done }

def W₂ : AllocView := { σ.g.V with heap := σ.g.V.heap.markRc [0x40] markMtRc }

def rdW : ByteReader := writeBytes rd 0x40 (rcBytes (markMtRc 1))

def n₁ : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [r0], []⟩, σ.mine, σ.mineTok, σ.hfTok, σ.callWin⟩

def n₂ : RunState :=
  ⟨⟨W₂, rdW, held, [] ++ markResetLedger σ.g.V.heap S held [] (wt1.done.drop r0.done.length),
      [], [], [], [], [wr1], []⟩, σ.mine, σ.mineTok, σ.hfTok, σ.callWin⟩

def n₃ : RunState :=
  ⟨⟨W₂, rdW, held, n₂.g.L ++ markResetLedger W₂.heap S held n₂.g.L (wt2.done.drop wr1.done.length),
      [], [], [], [], [wr2], []⟩, σ.mine, σ.mineTok, σ.hfTok, σ.callWin⟩

def n₄ : RunState := ⟨⟨W₂, rdW, held, n₃.g.L, [], [], [], [], [], []⟩, σ.mine, σ.mineTok, σ.hfTok, σ.callWin⟩

/-- `T` after the walk, unforced: `markMtRc 1 = -1`. -/
def T₂ : Obj := (tHdr₂, .sealed .thunk 24 [0, 0x80])

theorem W₂_T : W₂.heap 0x40 = some T₂ := by
  show σ.g.V.heap.markRc [0x40] markMtRc 0x40 = _
  simp only [LeanHeap.markRc, List.mem_singleton, ↓reduceIte, σ_T, Option.map_some]
  rfl

theorem W₂_F : W₂.heap 0x80 = some F := by decide

theorem W₂_K : W₂.heap 0x100 = some K := by decide

theorem markSetT : MarkSet isUnshared σ.g.V.heap 0x40 [0x40] where
  nodup := by decide
  sound := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact .root σ_T (by decide)
  root := fun _ _ _ => List.mem_singleton_self _
  closed := fun c hc o ho b hb ob hob hu => by
    simp only [List.mem_singleton] at hc; subst hc
    rw [σ_T] at ho; cases ho
    have : b = 0x80 := (by simpa [T, ObjBody.refs] using hb : b = 128 ∧ _).1
    subst this
    rw [show σ.g.V.heap 0x80 = some F from rfl] at hob; cases hob; exact absurd hu (by decide)

theorem preT : MarkPre isUnshared 0x40 σ.g.V := by
  refine ⟨.inr (by simp [LeanHeap.Live, σ_T]), fun M _ c _ o ho sz fs => ?_⟩
  have key : ∀ p ∈ l, ∀ sz fs, p.2.2 ≠ .sealed .external sz fs := by
    intro p hp sz fs; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [T, F, K]
  exact key _ (mem_of_lookup ho) sz fs

theorem wsplit₁ : MarkSplit A Qt σ.g n₁.g :=
  .start (parked := caller) (byCall := true) σ_T (by decide) (show 0 < caller 0x40 by decide) markSetT
    preT
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      refine ⟨fun h => h.2 rfl, List.not_mem_nil, GState.not_reserved_nil rfl _,
        not_reach_T ?_, not_reach fun _ h => List.not_mem_nil h⟩
      rintro (h | ⟨⟨o, ho, h0⟩, -⟩)
      · exact absurd h (by decide)
      · change σ.g.V.heap 0x40 = some o at ho
        rw [σ_T] at ho; cases ho; exact absurd h0 (by decide))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (wf.countWordAt σ_T) rfl

theorem wst1 : MarkStep isUnshared markMtRc (r0.walk σ.g.V.heap) wt1 :=
  .mark (x := 0x40) (rest := []) (o := T) rfl (by decide) σ_T (by decide)

theorem wdone₁ : wt1.done.drop r0.done.length = [0x40] := by decide

theorem n₂_L : n₂.g.L = [] := by
  show [] ++ markResetLedger σ.g.V.heap S held [] (wt1.done.drop r0.done.length) = []
  rw [List.nil_append, wdone₁]
  exact markResetLedger_eq_nil fun c hc o ho => by
    rw [List.mem_singleton] at hc
    subst hc; rw [σ_T] at ho; cases ho; decide

theorem supportV : Support σ.g.V.heap S := by
  refine ⟨by decide, fun a ha => ?_⟩
  cases h : σ.g.V.heap a with
  | none => rw [h] at ha; cases ha
  | some o =>
    have key : ∀ p ∈ l, p.1 ∈ S := by decide
    exact key _ (mem_of_lookup h)

theorem wwrites₂ : MarkWrites [0x40] markMtRc σ.g.V rd W₂ rdW := by
  refine ⟨rfl, fun x hx => ?_, fun c hc o ho => ?_⟩
  · have := hx 0x40 (List.mem_singleton_self _)
    exact writeBytes_writesOnly rd 0x40 _ x (by simp [rcBytes]; omega)
  · simp only [List.mem_singleton] at hc; subst hc
    rw [σ_T] at ho; cases ho; exact writeBytes_bytesAt _ _ _

theorem wfW : W₂.WF A rdW :=
  wf.markWrites (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact rfl)
    (fun c hc o ho => by
      simp only [List.mem_singleton] at hc; subst hc; rw [show V.heap 0x40 = some T from rfl] at ho; cases ho; unfold RcRange; decide)
    wwrites₂

theorem wsplit₂ : MarkSplit A Qt n₁.g n₂.g :=
  .step (i := 0) (r := r0) (S := S) (by rfl) (by rfl) (by rfl) wst1
    (fun _ => ⟨List.not_mem_nil, wf.countWordAt σ_T⟩)
    (fun y hy => by
      rw [wdone₁, List.mem_singleton] at hy; subst hy
      exact ⟨List.mem_singleton_self _, fun h => h.2 rfl, fun o ho => ⟨wf.1.objAt ho, fun _ => rfl⟩⟩)
    supportV (by rw [wdone₁]; exact wwrites₂) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) rfl

theorem wtodo₁ : wr1.todo = [0x80] := by decide

theorem wst2 : MarkStep isUnshared markMtRc (wr1.walk W₂.heap) wt2 :=
  .skip (x := 0x80) (rest := []) wtodo₁ (.inr ⟨F, W₂_F, by decide⟩)

theorem wdone₂ : wt2.done.drop wr1.done.length = [] := by decide

theorem supportW : Support W₂.heap S := by
  refine ⟨by decide, fun a ha => ?_⟩
  cases h : W₂.heap a with
  | none => rw [h] at ha; cases ha
  | some o =>
    have h' : (σ.g.V.heap a).isSome := by
      have : (W₂.heap a).isSome = (σ.g.V.heap a).isSome := by
        show (σ.g.V.heap.markRc [0x40] markMtRc a).isSome = _
        simp only [LeanHeap.markRc]; split <;> simp
      rw [← this, h]; rfl
    obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp h'
    have key : ∀ p ∈ l, p.1 ∈ S := by decide
    exact key _ (mem_of_lookup ho')

theorem wsplit₃ : MarkSplit A Qt n₂.g n₃.g :=
  .step (i := 0) (r := wr1) (S := S) (by rfl) (by rfl) wtodo₁ wst2
    (fun _ => ⟨List.not_mem_nil, wfW.countWordAt W₂_F⟩)
    (fun y hy => by rw [wdone₂] at hy; cases hy)
    supportW (by
      rw [wdone₂]
      refine ⟨by rw [LeanHeap.markRc_nil]; rfl, fun _ _ => rfl, fun _ h => by cases h⟩)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) rfl

theorem n₃_L : n₃.g.L = [] := by
  show n₂.g.L ++ markResetLedger W₂.heap S held n₂.g.L (wt2.done.drop wr1.done.length) = []
  rw [wdone₂, n₂_L]; simp [markResetLedger]

theorem wsplit₄ : MarkSplit A Qt n₃.g n₄.g :=
  .finish (i := 0) (r := wr2) (by rfl) (by rfl) (by decide)
    (fun m hm => by
      rw [show wr2.done = [0x40] by decide, List.mem_singleton] at hm
      subst hm
      refine ⟨_, W₂_T, wfW.1.objAt W₂_T, fun _ => by rw [n₃_L]; rfl, fun b hb => ?_⟩
      have : b = 0x80 := (by simpa [T₂, ObjBody.refs] using hb : b = 128 ∧ _).1
      subst this
      exact .inr ⟨⟨F, W₂_F, by decide⟩, List.not_mem_nil, fun ⟨r, hr, _⟩ => by
        simp only [n₃, List.mem_singleton] at hr; subst hr; revert ‹_›; decide⟩)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (fun x h => h.elim (fun h => absurd h (GState.not_reserved_nil rfl x))
      fun h => absurd h (GState.not_marked_nil rfl x))
    (by decide) rfl

theorem wwalk₁ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) σ n₁ :=
  .walk wsplit₁ rfl
    (fun r hr _ => by
      change r ∈ ([] : List Marking) ++ [r0] at hr
      simp only [List.nil_append, List.mem_singleton] at hr
      subst hr; exact ⟨rfl, fun q => Nat.le_add_left _ _⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem wwalk₂ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) n₁ n₂ :=
  .walk wsplit₂ rfl
    (fun r hr _ => by
      change r ∈ [r0] ++ [wr1] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, fun q => Nat.le_add_left _ _⟩
      · exact ⟨rfl, fun q => Nat.le_add_left _ _⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem wwalk₃ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) n₂ n₃ :=
  .walk wsplit₃ rfl
    (fun r hr _ => by
      change r ∈ [wr1] ++ [wr2] at hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact ⟨rfl, fun q => Nat.le_add_left _ _⟩
      · exact ⟨rfl, fun q => Nat.le_add_left _ _⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem wwalk₄ : OwnStep A [] Qt caller (fun _ => 0) (fun _ => 0) n₃ n₄ :=
  .walk wsplit₄ rfl
    (fun r hr _ => by
      change r ∈ [wr2] ++ ([] : List Marking) at hr
      simp only [List.append_nil, List.mem_singleton] at hr
      subst hr; exact ⟨rfl, fun q => Nat.le_add_left _ _⟩)
    (by decide) rfl rfl rfl rfl rfl

theorem n_busy₁ : ¬ n₁.g.CallIdle :=
  fun h => absurd (h r0 (show r0 ∈ n₁.g.marks from List.mem_singleton_self _)) (by decide)

theorem n_busy₂ : ¬ n₂.g.CallIdle :=
  fun h => absurd (h wr1 (show wr1 ∈ n₂.g.marks from List.mem_singleton_self _)) (by decide)

theorem n_busy₃ : ¬ n₃.g.CallIdle :=
  fun h => absurd (h wr2 (show wr2 ∈ n₃.g.marks from List.mem_singleton_self _)) (by decide)

/-- **The call shares the lent unforced `T` itself**: its own walk of `T`
before any claim, `T` marked, its closure `F` pushed and skipped. -/
theorem share₀ : ThunkForceShared.ShareWalk A [] Q caller 0x40 σ n₄ :=
  ⟨_, _, _, _, _, _, _, _, σ, n₁, n₃, .done _, GState.callIdle_nil rfl, wwalk₁, n_busy₁,
    .own ⟨wwalk₂, n_busy₂⟩ (.own ⟨wwalk₃, n_busy₃⟩ (.done _)), wwalk₄, GState.callIdle_nil rfl, r0,
    List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩

/-! ### The forcing from the walk's finish, on the shared path -/

theorem n₄_prot : (∃ hdr₂, n₄.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0, 0x80]) ∧
      isUnshared hdr₂.rc = false) ∧ Discipline Q caller n₄ ∧ n₄.Laid A caller ∧ n₄.g.TokensOK ∧
    n₄.g.CallIdle :=
  share₀.protect disc laid toks rfl (by decide) σ_T (by decide)

def rdC : ByteReader := writeBytes rdW 0x50 (leBytes 8 0)

theorem hwC : WritesOnly rdW rdC (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rdW 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hzC : WordAt rdC (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

/-- The claimed state, on the shared path. -/
def κ : RunState := n₄.thunkClaim 0x40 tHdr₂ 24 0x80 rdC

theorem claimC : OwnStepM A [] Qt Q caller (fun _ => 0) (argRefs [0x80]) n₄ κ :=
  OwnStepM.thunkClaimShared (A := A) n₄ n₄_prot.2.1 n₄_prot.2.2.1 (by decide) W₂_T (by decide)
    (by decide) hwC hzC (GState.callIdle_nil rfl)

theorem discκ : Discipline Q caller κ := (claimC.discipline_mut hQ₀ hM n₄_prot.2.1).2.1

theorem laidκ : κ.Laid A caller := claimC.laid (n₄_prot.2.1.mono hQ₀) n₄_prot.2.2.1

theorem toksκ : κ.g.TokensOK := claimC.tokens n₄_prot.2.2.1 n₄_prot.2.2.2.1

theorem κ_F : κ.g.V.heap 0x80 = some F := by decide

theorem κ_K : κ.g.V.heap 0x100 = some K := by decide

def VIκ : AllocView :=
  { κ.g.V with heap := fun c => (κ.g.V.heap c).map fun o =>
      ({ o.1 with rc := incIter o.1.rc ([0x100].count c) }, o.2) }

def rdIκ : ByteReader := writeBytes rdC 0x100 (rcBytes (-2))

theorem hincKκ : IncEach (ObjBody.closure 0x2000 2 [0x100]).refs κ.g.V rdC VIκ rdIκ := by
  rw [fRefs]
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · exact writeBytes_writesOnly rdC 0x100 (rcBytes (-2)) x
      (by have := hx 0x100 K κ_K (by decide); simpa [rcBytes] using this)
  · by_cases h : c = 0x100
    · subst h
      rw [κ_K] at hc
      cases hc; exact writeBytes_bytesAt _ _ _
    · have h0 : [0x100].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hne; exact absurd rfl hne

theorem VIκ_F : VIκ.heap 0x80 = some F := by decide

def Vrκ : AllocView := { VIκ with heap := VIκ.heap.setRc 0x80 (-1) }

def rdrκ : ByteReader := writeBytes rdIκ 0x80 (rcBytes (-1))

theorem hdecFκ : DecRef 0x80 VIκ rdIκ (.ok (Vrκ, rdrκ)) := by
  refine ⟨_, VIκ_F, ?_⟩
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, VIκ_F, rfl, fun x hx => writeBytes_writesOnly _ 0x80 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

theorem hrelκ : ReleaseClosure 0x80 κ.g.V rdC Vrκ rdrκ :=
  ⟨fHdr, 0x2000, 2, [0x100], κ_F, by
    rw [iteF (show ¬ fHdr.rc = 1 by decide)]
    exact ⟨VIκ, rdIκ, hincKκ, hdecFκ⟩⟩

theorem Vrκ_K : Vrκ.heap 0x100 = some K₂ := by decide

theorem happκ (E : RuntimeEnv A) :
    Apply1 kSpecs E 0x80 (box 0) (n₄.g.V.setThunk 0x40 tHdr₂ 24 0 0) rdC (.ok (0x100, Vrκ, rdrκ)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], κ_F, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨kSpec, rfl, Vrκ, rdrκ, hrelκ, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

theorem hdomκ (E : RuntimeEnv A) : ApplyDom A [] Q Q caller kSpecs E (fun _ _ => True) 2 κ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [κ_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw hq => ?_, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS Vc rdc' _ s₁ _ => ?_⟩
  · rw [fRefs, List.mem_singleton] at hw; subst hw
    exact absurd (show (0x100 : Nat) = 0x40 from hq) (by decide)
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine liftsReturn 0x100 (by decide) (funext hargs) (fun obs out h => ?_) (Nat.le_refl 0) trivial
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [0x100] ++ [box 0] = [r, box 0] := hg
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-- **The call shares the lent `T`, then forces it as the shared path's
winner** (`ThunkForceShared.shareThenWin`): its own walk of the unforced
`T` (`T` at `-1`, protected again at the finish), then the claim of the
shared `T`, `F`'s application by its contract (the shared release), no
marking (`K` multi-threaded) and the store. The whole is one run from
`σ`, and the forcing from the walk's finish a winner's outcome. -/
example (E : RuntimeEnv A) : isUnshared tHdr₂.rc = false ∧ ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStep A [] Qt caller) (OtherStep A [] Qt caller) c p σ u ∧ u.mine = n₄.mine ∧
      (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x100, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧ u.g.TokensOK ∧ u.g.CallIdle ∧
      ThunkForceShared.Outcome A [] Q caller kSpecs E 0x40 0x100 n₄ u := by
  obtain ⟨c₂, p₂, u₀, hrun, huV, hurd, hum, -, hui, -⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2 κ (happκ E).2 (hdomκ E)
      discκ laidκ toksκ (GState.callIdle_nil rfl) (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hmu : ∀ q, u₀.mine q = n₄.mine q + resultRefs 0x100 q := fun q => by
    have := hum q
    rw [argRefs_F] at this
    show u₀.mine q = 0 + resultRefs 0x100 q
    change u₀.mine q + argRefs [0x80] q = (0 + argRefs [0x80] q) + resultRefs 0x100 q at this
    omega
  have huK : u₀.g.V.heap 0x100 = some K₂ := by rw [huV]; exact Vrκ_K
  exact ThunkForceShared.shareThenWin (A := A) σ disc laid toks rfl (by decide) σ_T (by decide) share₀
    (.done _) (GState.callIdle_nil rfl) W₂_T (by decide) hwC hzC (happκ E) hrun.of_above huV hurd hmu hui (fun h => absurd h (by decide))
    (.inl ⟨⟨_, _, .done _⟩, .inr ⟨K₂, huK, by decide⟩⟩) fun _ x hx => by
      obtain rfl := leaf_only huK rfl hx
      exact ⟨K₂, huK, by decide⟩

end LeanObjectModelTests.OwnForceMixedOutcome
