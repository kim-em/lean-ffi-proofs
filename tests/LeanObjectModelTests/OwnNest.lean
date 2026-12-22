/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules

/-!
# Applications through a closure as one caller run, on a small heap

Non-vacuity of the compositions of `OwnNest.lean`, every premise
discharged on a concrete heap and bytes, with the applications at the
arms `ApplyAux`'s dispatch picks (`applyCase`). The heap holds:
- an exclusive closure `eC` of arity 1 at `0x40`, no fixed argument;
- a shared closure `sC` (count 2, single-threaded: the other reference
  is the caller's frame's, a suspended frame of the same thread) of
  arity 2 at `0x100`, with one fixed argument, the
  constructor `K` at `0x200` (count 1, `sC`'s edge);
- a multi-threaded constructor `B` at `0x300` (count `-2`), protected
  (`Q`), the call holding one reference and its caller's frame the
  other;
- a single-threaded constructor `C` at `0x380` (count 1), protected, the
  call's alone.

The call holds `eC`, `sC`, `B` and `C`, and keeps `B` and `C` over every
call.
- `apply_oversat` of `eC` to two scalars (`OverCall.nestRun`, the
  exclusive arm): `eC` retired, its block the call's raw token, the
  identity's run nested (no step), the block freed by `OverReturn`.
- `apply_oversat` of `sC` to two scalars (the shared arm): `K`
  incremented, the code's run nested from the callee's entry, of its
  discipline and laid out (both given by `OverCall.nestRun`): it drops
  `K`'s reference, its domain derived, and holds nothing at its end (an
  ownership trace consistent with returning the scalar: no returned
  word or `CodeSpec.Post` is checked); then
  `sC` dropped by `OverReturn` from 2 to 1, on the bytes.
- `lean_apply_1` of `eC` (`ReleaseClosure.nestRun`, the saturated arm):
  `eC` freed, the identity's run nested.

In each, `hcom` is a new obligation, met: `C`, which the caller's frame
does not hold, is kept, and its count and the call's reference to it
are committed (no increment of it pending); `B`'s commitment the
caller's discipline gives. The callee's frame holds the kept
references (`calleeHf`), the callee none; after `resume`, the call
holds them again. For the exclusive `apply_oversat`, the retired
block's token is the call's, not the callee's (its frame's), and the
call's again after.
-/

namespace LeanObjectModelTests.OwnNest

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-- The exclusive identity-code closure (arity 1, nothing fixed). -/
def eHdr : ObjHdr := ⟨1, 0, 0, Layout.tagClosure⟩
def eC : Obj := (eHdr, .closure 0x1000 1 [])

/-- The shared closure (count 2, arity 2), its fixed argument `K`. -/
def sHdr : ObjHdr := ⟨2, 0, 1, Layout.tagClosure⟩
def sC : Obj := (sHdr, .closure 0x1000 2 [0x200])

/-- `sC`'s fixed argument, counting `sC`'s edge. -/
def K : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

/-- The protected multi-threaded constructor, which the caller's frame
retains. -/
def B : Obj := (⟨-2, 8, 0, 0⟩, .ctor [] [])

/-- A protected single-threaded constructor the call alone holds (its
caller's frame holds none of it): its commitment over a call is the
caller's new obligation (`hcom`). -/
def C : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x40, eC), (0x100, sC), (0x200, K), (0x300, B), (0x380, C)]

def V : AllocView :=
  ⟨.ofList l, [], [(0x40, 24), (0x100, 32), (0x200, 8), (0x300, 8), (0x380, 8)]⟩

def rd : ByteReader := readerOf l

/-- The thread's references: the call's to `eC`, `sC`, `B` and `C`, its
caller's frame's to `sC` and `B`. -/
def held : Nat → Nat := heldOf [(0x40, 1), (0x100, 2), (0x300, 2), (0x380, 1)]

def mine : Nat → Nat := heldOf [(0x40, 1), (0x100, 1), (0x300, 1), (0x380, 1)]

def caller : Nat → Nat := heldOf [(0x100, 1), (0x300, 1)]

def Q : Nat → Prop := fun q => q = 0x300 ∨ q = 0x380

def s : RunState := ⟨⟨V, rd, held, [], [], [], [], [], []⟩, mine, fun _ => False, fun _ => False⟩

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

/-- The addresses the fixture names. -/
def Off (q : Nat) : Prop := q ≠ 0x40 ∧ q ≠ 0x100 ∧ q ≠ 0x300 ∧ q ≠ 0x380

theorem heldOf_off (hl : List (Nat × Nat)) {q : Nat} (h : Off q)
    (hk : ∀ p ∈ hl, p.1 = 0x40 ∨ p.1 = 0x100 ∨ p.1 = 0x300 ∨ p.1 = 0x380) : heldOf hl q = 0 := by
  unfold heldOf
  cases hq : hl.lookup q with
  | none => rfl
  | some v =>
    have := mem_of_lookup hq
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases hk _ this with e | e | e | e <;> simp only at e <;> omega

theorem cases4 {P : Nat → Prop} (h1 : P 0x40) (h2 : P 0x100) (h3 : P 0x300) (h4 : P 0x380)
    (h0 : ∀ q, Off q → P q) (q : Nat) : P q := by
  by_cases e1 : q = 0x40
  · subst e1; exact h1
  by_cases e2 : q = 0x100
  · subst e2; exact h2
  by_cases e3 : q = 0x300
  · subst e3; exact h3
  by_cases e4 : q = 0x380
  · subst e4; exact h4
  exact h0 q ⟨e1, e2, e3, e4⟩

theorem zero_off {q : Nat} (h : Off q) : held q = 0 ∧ mine q = 0 ∧ caller q = 0 :=
  ⟨heldOf_off _ h (by decide), heldOf_off _ h (by decide), heldOf_off _ h (by decide)⟩

/-- Nothing refers to `C`: no owning edge reaches it. -/
theorem not_reach_C {roots : Nat → Prop} (hr : ¬ roots 0x380) :
    ¬ OwnedReach V.heap [] (fun _ => True) roots 0x380 := by
  have key : ∀ p ∈ l, p.2.2.refs.count 0x380 = 0 := by decide
  intro h
  cases h with
  | root h => exact hr h
  | edge _ hy hlt _ =>
    rw [key _ (mem_of_lookup hy)] at hlt; exact absurd hlt (by simp)

theorem disc : Discipline Q caller s where
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl <| cases4 (P := fun q => s.mine q + caller q ≤ s.g.held q) (by decide) (by decide)
    (by decide) (by decide) fun q h => by
      obtain ⟨h1, h2, h3⟩ := zero_off h; show mine q + caller q ≤ held q; omega
  committed := RunState.committed_of_nil rfl fun q hq h => by
    rcases hq with rfl | rfl
    · show mine 0x300 + caller 0x300 + 0 ≤ held 0x300; decide
    · exact absurd h (by decide)
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  skipped _ _ _ _ h := by cases h
  callParked := (GState.callIdle_nil (g := s.g) rfl).callParked_le s.mine
  callMark := (GState.callIdle_nil (g := s.g) rfl).callMark
  callOne := (GState.callIdle_nil (g := s.g) rfl).callOne
  undercount _ _ _ _ _ h := by cases h
  retained a o ha hx hrc := by
    rcases ha with rfl | rfl
    · exact .root (by decide)
    · have e : s.g.V.heap 0x380 = some C := show V.heap 0x380 = some C by decide
      rw [e] at hx; cases hx; exact absurd hrc (by decide)
  owned a o ha ho h := by
    rcases ha with rfl | rfl
    · have e : s.g.V.heap 0x300 = some B := show V.heap 0x300 = some B by decide
      rw [e] at ho; cases ho; exact absurd h (by decide)
    · refine ⟨not_reach_C ?_, not_reach_C ?_⟩
      · rintro (h | ⟨⟨o', ho', h0⟩, -⟩)
        · exact absurd h (by decide)
        · have e : s.g.V.heap 0x380 = some C := show V.heap 0x380 = some C by decide
          rw [e] at ho'; cases ho'; exact absurd h0 (by decide)
      · intro h; cases h
  staleSource _ _ h := absurd h (by simp [s])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge _ _ h := absurd h (by simp [s])
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)

theorem laid : s.Laid A caller := wf.laid.laidOff

theorem toks : s.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [s, V] at hb

theorem notQ {x : Nat} (h1 : x ≠ 0x300) (h2 : x ≠ 0x380) : ¬ Q x := fun h => h.elim h1 h2

/-- `hcom`, met: of the protected objects the call keeps over each call,
`C` is not its caller's frame's (`B` is), and its count and the call's
reference to it are committed, no increment of it pending. -/
theorem hcom_C (q : Nat) (hq : Q q) (h0 : caller q = 0) :
    s.mine q + s.g.markHeld q + s.g.L.count (.incPending q) ≤ s.g.held q := by
  rw [GState.markHeld_nil rfl, Nat.add_zero]
  rcases hq with rfl | rfl
  · exact absurd h0 (by decide)
  · show mine 0x380 + 0 ≤ held 0x380; decide

/-- No reference of scalar arguments is the call's to pass. -/
theorem argRefs_scalars (q : Nat) : argRefs [box 0, box 3] q = 0 := by
  unfold argRefs; split
  · rfl
  · rename_i h
    simp only [List.count_cons, List.count_nil]
    have h0 : (box 0 == q) = false := beq_false_of_ne fun e => h (e ▸ box_isScalar 0)
    have h3 : (box 3 == q) = false := beq_false_of_ne fun e => h (e ▸ box_isScalar 3)
    simp [h0, h3]

theorem argRefs_take (q : Nat) : argRefs ([box 0, box 3].take 1) q = 0 := by
  unfold argRefs; split
  · rfl
  · rename_i h
    exact List.count_eq_zero.mpr fun hm => h (by rw [List.mem_singleton.mp hm]; exact box_isScalar 0)

/-! ## `apply_oversat` of the exclusive closure -/

/-- `ApplyAux` dispatches `eC` applied to two arguments to
`apply_oversat`, the release after the call, the code taking one. -/
example : applyCase ([] : List Nat).length 1 [box 0, box 3].length = .over false := by decide

theorem eOverCall : OverCall false 0x40 eHdr 0x1000 1 [] 24 s.g.V s.g.rd (V.retire 0x40 24) rd := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteT (show eHdr.rc = 1 from rfl)]
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- The arguments the code takes: none of them a reference. -/
abbrev aE : Nat → Nat := argRefs ([] ++ [box 0, box 3].take 1)

/-- **`apply_oversat` of the exclusive closure as one caller run**
(`OverCall.nestRun`): `eC` retired, the code's (identity) run nested,
the retired block freed. At the code call, the retired block's token is
the call's; in the callee it is its frame's, not its own (the callee
cannot spend it), and after `resume` the call's again; the call's
reference to `B` likewise (kept, so the callee's frame's, the callee
holding none of it). -/
example : ∃ s₁ : RunState,
    (s₁.callee aE).mine 0x300 = 0 ∧ s₁.calleeHf caller aE 0x300 = 2 ∧
    ¬ (s₁.callee aE).mineTok (0x40, 24) ∧ (s₁.callee aE).hfTok (0x40, 24) ∧
    (s₁.resume aE (s₁.callee aE)).mineTok (0x40, 24) ∧
    (s₁.resume aE (s₁.callee aE)).mine 0x300 = 1 ∧
    ∃ (c p : Nat → Nat) (σ₃ : RunState),
      GRun (OwnStep A Q caller) (OtherStep A Q caller) c p s σ₃ ∧
      σ₃.g.V = { V.retire 0x40 24 with pending := (V.retire 0x40 24).pending.erase (0x40, 24) } ∧
      σ₃.g.V.heap 0x40 = none ∧ σ₃.g.V.pending = [] ∧ σ₃.mine 0x40 = 0 ∧ σ₃.mine 0x300 = 1 := by
  obtain ⟨s₁, -, hV₁, hrd₁, hm₁, -, -, hmk₁, -, hmt₁, -, -, -, -, -, -, hk⟩ :=
    OverCall.nestRun (A := A) (Q := Q) (hf := caller) (k := 1) (args := [box 0, box 3]) s
      eOverCall rfl disc laid toks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_scalars]
        refine cases4 (P := fun q => 0 + single 0x40 q ≤ s.mine q) (by decide) (by decide)
          (by decide) (by decide) (fun q h => ?_) q
        obtain ⟨h1, -, -, -⟩ := h; simp [single, h1])
      (fun q hq h0 _ => hcom_C q hq h0)
      (fun _ => notQ (by decide) (by decide)) (fun _ => ⟨StaleOnly.nil _, fun h => nomatch h⟩)
      (fun h => absurd rfl h) (fun h => nomatch h)
  have ha : ∀ q, aE q = 0 := fun q => by simp only [aE, List.nil_append]; exact argRefs_take q
  have htok := hmt₁ rfl rfl
  have hB : s₁.mine 0x300 = 1 := by rw [hm₁]; decide
  have hret : OverReturn false 0x40 eHdr 24 rd (s₁.callee aE).g.V (s₁.callee aE).g.rd
      { V.retire 0x40 24 with pending := (V.retire 0x40 24).pending.erase (0x40, 24) } rd := by
    show OverReturn false 0x40 eHdr 24 rd s₁.g.V s₁.g.rd _ _
    rw [hV₁, hrd₁]
    unfold OverReturn
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [iteT (show eHdr.rc = 1 from rfl)]
    exact ⟨by simp [AllocView.retire, V], fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hidle₁ : s₁.g.CallIdle := GState.callIdle_nil (by rw [hmk₁]; rfl)
  obtain ⟨σ₃, -, hV₃, -, -, -, hm₃, hrun⟩ := hk (GRun.done _) hidle₁ hret (fun _ h => absurd rfl h)
  refine ⟨s₁, ha 0x300, ?_, id, .inr htok, .inr htok, ?_, _, _, σ₃, hrun, hV₃,
    by rw [hV₃]; simp [AllocView.retire, LeanHeap.erase], by rw [hV₃]; simp [AllocView.retire, V],
    ?_, ?_⟩
  · show caller 0x300 + (s₁.mine 0x300 - aE 0x300) = 2; rw [hB, ha]; decide
  · show aE 0x300 + (s₁.mine 0x300 - aE 0x300) = 1; rw [hB, ha]
  · rw [hm₃]; simp only [RunState.resume, RunState.callee, hm₁]; decide
  · rw [hm₃]; simp only [RunState.resume, RunState.callee, hm₁]; decide

/-! ## `apply_oversat` of the shared closure -/

/-- `ApplyAux` dispatches `sC` (one fixed argument, arity 2) applied to
two arguments to `apply_oversat`, the code taking one. -/
example : applyCase [0x200].length 2 [box 0, box 3].length = .over false := by decide

theorem sRefs : (ObjBody.closure 0x1000 2 [0x200]).refs = [0x200] := by decide

/-- The view after `apply_oversat`'s increment of `K`. -/
def sInc : AllocView :=
  { V with heap := fun c => (V.heap c).map fun o =>
      ({ o.1 with rc := incIter o.1.rc ([0x200].count c) }, o.2) }

def rdInc : ByteReader := writeBytes rd 0x200 (rcBytes 2)

theorem sOverCall : OverCall false 0x100 sHdr 0x1000 2 [0x200] 32 s.g.V s.g.rd sInc rdInc := by
  unfold OverCall
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [iteF (show sHdr.rc ≠ 1 by decide), sRefs]
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · exact writeBytes_writesOnly rd 0x200 (rcBytes 2) x
      (by have := hx 0x200 K rfl (by decide); simpa [rcBytes] using this)
  · by_cases h : c = 0x200
    · subst h
      rw [show s.g.V.heap 0x200 = some K from rfl] at hc
      cases hc; exact writeBytes_bytesAt _ _ _
    · have h0 : [0x200].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hne; exact absurd rfl hne

theorem sInc_f : sInc.heap 0x100 = some sC := by decide

/-- The arguments the code takes: `K`'s reference and a scalar. -/
abbrev aS : Nat → Nat := argRefs ([0x200] ++ [box 0, box 3].take 1)

/-- `K` after the increment. -/
def K2 : Obj := (⟨2, 8, 0, 0⟩, .ctor [] [])

theorem sInc_K : sInc.heap 0x200 = some K2 := by decide

/-- The view and bytes after the code's drop of `K`. -/
def VK : AllocView := { sInc with heap := sInc.heap.setRc 0x200 1 }

def rdK : ByteReader := writeBytes rdInc 0x200 (rcBytes 1)

theorem VK_f : VK.heap 0x100 = some sC := by decide

/-- **`apply_oversat` of the shared closure as one caller run**
(`OverCall.nestRun`): `K` incremented (`lean_inc`, on the bytes); the
code's run nested, from the callee's entry, of its discipline and laid
out (`OverCall.nestRun` gives both): the code drops the reference to
`K` it is passed (`OwnStep.decRefRun`, its domain derived,
`Discipline.dropPreGlobal`) and holds nothing at its end (consistent
with returning the scalar, which is not checked);
then `sC` dropped from 2 to 1 (`OverReturn`, its count word written).
The drop's domain at the code's end is derived but for `hret`, met:
`sC`'s count is 2, so the drop exhausts nothing, and it touches neither
protected object (`C` is single-threaded and not `sC`). -/
example : ∃ (c p : Nat → Nat) (σ₃ : RunState),
    GRun (OwnStep A Q caller) (OtherStep A Q caller) c p s σ₃ ∧
    σ₃.g.V = { VK with heap := VK.heap.setRc 0x100 1 } ∧
    σ₃.g.rd = writeBytes rdK 0x100 (rcBytes 1) ∧
    σ₃.mine 0x100 = 0 ∧ σ₃.mine 0x200 = 0 ∧ σ₃.mine 0x300 = 1 ∧ σ₃.mine 0x380 = 1 := by
  obtain ⟨s₁, -, hV₁, hrd₁, hm₁, -, -, hmk₁, -, -, -, -, -, -, hdC, hlC, hk⟩ :=
    OverCall.nestRun (A := A) (Q := Q) (hf := caller) (k := 1) (args := [box 0, box 3]) s
      sOverCall rfl disc laid toks (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_scalars]
        refine cases4 (P := fun q => 0 + single 0x100 q ≤ s.mine q) (by decide) (by decide)
          (by decide) (by decide) (fun q h => ?_) q
        obtain ⟨-, h2, -, -⟩ := h; simp [single, h2])
      (fun q hq h0 _ => hcom_C q hq h0)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun _ w hw hq => by
        rw [sRefs, List.mem_singleton] at hw; subst hw
        exact absurd hq (notQ (by decide) (by decide)))
      (fun h => nomatch h)
  have hidle₁ : s₁.g.CallIdle := GState.callIdle_nil (by rw [hmk₁]; rfl)
  have hVc : (s₁.callee aS).g.V = sInc := hV₁
  have hrdc : (s₁.callee aS).g.rd = rdInc := hrd₁
  -- the code drops `K`: its domain derived at the callee's entry
  have hnoK : ∀ c, ¬ DropExhausts sInc.heap 0x200 c := fun c hc => by
    obtain ⟨o, ho, hn⟩ := hc.root
    rw [sInc_K] at ho; cases ho; exact absurd hn (by decide)
  have hdomK := hdC.dropPreGlobal hlC (a := 0x200) (show 1 ≤ aS 0x200 by decide)
    (fun _ _ c hc => absurd hc (by rw [hVc]; exact hnoK c))
    (fun c hc => absurd hc (by rw [hVc]; exact hnoK c))
  have hdecK : DecRef 0x200 (s₁.callee aS).g.V (s₁.callee aS).g.rd (.ok (VK, rdK)) := by
    rw [hVc, hrdc]
    refine ⟨_, sInc_K, ?_⟩
    simp only [K2, decRef_st (show (1 : Int) < 2 by decide)]
    simp only [show ¬ ((2 : Int) - 1 = 2) by decide, ↓reduceIte]
    exact ⟨_, sInc_K, rfl, fun x hx => writeBytes_writesOnly _ 0x200 (rcBytes 1) x
      (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩
  obtain ⟨LK, hcal⟩ := OwnStep.decRefRun (A := A) (Q := Q) (hf := s₁.calleeHf caller aS)
    (env := OtherStep A Q (s₁.calleeHf caller aS)) (s₁.callee aS) hdomK hdecK
    (show 1 ≤ aS 0x200 by decide) (fun x _ hq _ _ => by
      show VK.heap x = (s₁.callee aS).g.V.heap x
      rw [hVc]; rcases hq with rfl | rfl <;> simp [VK, LeanHeap.setRc]) hidle₁
  -- `sC` dropped after the code
  have hdec : OverReturn false 0x100 sHdr 32 rdInc VK rdK
      { VK with heap := VK.heap.setRc 0x100 1 } (writeBytes rdK 0x100 (rcBytes 1)) := by
    unfold OverReturn
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [iteF (show sHdr.rc ≠ 1 by decide)]
    refine ⟨_, VK_f, ?_⟩
    simp only [sC, sHdr, decRef_st (show (1 : Int) < 2 by decide)]
    simp only [show ¬ ((2 : Int) - 1 = 2) by decide, ↓reduceIte]
    exact ⟨_, VK_f, rfl, fun x hx => writeBytes_writesOnly _ 0x100 (rcBytes 1) x
      (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩
  have hno : ∀ c, ¬ DropExhausts VK.heap 0x100 c := fun c hc => by
    obtain ⟨o, ho, hn⟩ := hc.root
    rw [VK_f] at ho; cases ho; exact absurd hn (by decide)
  obtain ⟨σ₃, -, hV₃, hrd₃, -, -, hm₃, hrun⟩ := hk hcal hidle₁ hdec (fun _ _ => by
    refine ⟨fun _ _ c hc => absurd hc (hno c), fun c hc => absurd hc (hno c),
      fun x ox hq hx hpos => ?_⟩
    rcases hq with rfl | rfl
    · rw [show VK.heap 0x300 = some B by decide] at hx
      cases hx; exact absurd hpos (by decide)
    · rintro (e | ⟨b, -, hb, -, -⟩)
      · exact absurd e (by decide)
      · exact hno b hb)
  refine ⟨_, _, σ₃, hrun, hV₃, hrd₃, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hm₃]; simp only [RunState.resume, RunState.callee, hm₁]; decide

/-! ## `lean_apply_1` of the exclusive closure, saturated -/

/-- `ApplyAux` dispatches `eC` applied to one argument to the saturated
arm. -/
example : applyCase ([] : List Nat).length 1 [box 0].length = .exact := by decide

/-- **The saturated application as one caller run**
(`ReleaseClosure.nestRun`): `eC` freed (`lean_free_object`, the call's
reference consumed), the code's run nested; the call keeps `B`. -/
example : ∃ (c p : Nat → Nat) (σ : RunState),
    GRun (OwnStep A Q caller) (OtherStep A Q caller) c p s σ ∧ σ.g.V = V.freeObj 0x40 ∧
      σ.mine 0x40 = 0 ∧ σ.mine 0x300 = 1 := by
  have hrel : ReleaseClosure 0x40 s.g.V s.g.rd (V.freeObj 0x40) rd :=
    ⟨eHdr, 0x1000, 1, [], rfl, by
      rw [iteT (show eHdr.rc = 1 from rfl)]
      exact ⟨eC, 24, rfl, by decide, rfl, fun _ _ => rfl⟩⟩
  obtain ⟨s₁, -, hV₁, -, hm₁, -, -, -, -, -, -, -, -, hk⟩ :=
    ReleaseClosure.nestRun (A := A) (Q := Q) (hf := caller) (args := [box 0]) s hrel rfl disc laid
      (GState.callIdle_nil rfl)
      (fun q => by
        rw [show argRefs [box 0] q = 0 from argRefs_take q]
        refine cases4 (P := fun q => 0 + single 0x40 q ≤ s.mine q) (by decide) (by decide)
          (by decide) (by decide) (fun q h => ?_) q
        obtain ⟨h1, -, -, -⟩ := h; simp [single, h1])
      (fun q hq h0 _ => hcom_C q hq h0)
      (fun _ => ⟨StaleOnly.nil _, show (0x40, eC.extent) ∈ V.blocks by decide, notQ (by decide) (by decide)⟩)
      (fun h => absurd rfl h)
  obtain ⟨hrun, hm⟩ := hk (GRun.done _)
  refine ⟨_, _, _, hrun, hV₁, ?_, ?_⟩
  · rw [hm]; simp only [RunState.callee]; decide
  · rw [hm]; simp only [RunState.callee]; decide

end LeanObjectModelTests.OwnNest
