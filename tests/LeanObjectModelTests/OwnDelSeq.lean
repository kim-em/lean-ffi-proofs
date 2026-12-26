/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps

/-!
# Tests for `OwnDel`: the other threads' edits, sequenced

One sequenced run of the call's release with its deletion (`seqFull`, a
`SeqRD` run from entry, every state reached by its steps from one with no
deletion in progress): the call tests `Y` at `-1` (`OwnRel.check`,
opening its release); another thread starts and frees `X` (`OtherStepT`
steps at the release phase, `EnvE_R`), its run left empty; the call's
deletion starts at `Y` (`OwnDelStart`, its run pushed at `0`) and frees it
(`OwnDelLoop`), leaving two empty runs, the call's at `0`. Then the other
threads' edges during the deletion, each an `OtherStepT` step with the
edit it makes (`EnvE_RDAt`), hidden in `EnvE_RD`, one per `DelsEdit`
constructor: the finish of `X`'s run at `1` (`erase 1`, the cursor kept),
a step leaving the list (`keep`, another thread's increment of the
persistent `W`, `EnvStepX.prim`), the
start of `Z`'s deletion (`push`, the cursor to `1`), its free (`touch 0`,
the cursor kept) and its finish (`erase 0`, an earlier run, the cursor
back to `0`).
- **Two equal runs at the boundary** (`boundary_erase0`, `boundary_erase1`,
  `boundary_same`): at the state with the two empty runs, the finish's
  `OtherStepT` step is no `erase 0` edge (the call's run) for any
  post-phase, and is an `erase 1` edge, an `EnvE_RD` edge and a one-step
  `SeqRD` run; both erases leave the same list, and the call's run after
  it is its run before.
-/

namespace LeanObjectModelTests.OwnDelSeq

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf mem_of_lookup globalCount_of_check)
open LeanObjectModelTests.RelySteps (box setRcBytes setRcBytes_at setRcBytes_writes)

private abbrev A : AddrProfile := .aarch64_va48

/-- The call's thread. -/
abbrev tid : Nat := 7
/-- Another thread's. -/
abbrev tE : Nat := 3

/-- Four childless boxes: `X` (`0x400`) and `Z` (`0x80`) single-threaded,
the other thread's; `Y` (`0x40`) multi-threaded at `-1`, the call's; `W`
(`0x100`) persistent, the other thread's. -/
def lS : List (Nat × Obj) := [(0x400, box 1), (0x40, box (-1)), (0x80, box 1), (0x100, box 0)]
def V₀ : AllocView := ⟨.ofList lS, [], [(0x400, 16), (0x40, 16), (0x80, 16), (0x100, 16)]⟩

theorem wf₀ : ∃ rd, V₀.WF A rd := by
  obtain ⟨rd, h, hW⟩ := HeapListOK.encodes_within (A := A) (l := lS) (by decide) (by decide)
  refine ⟨rd, h, List.nodup_nil, by simp [V₀], by decide, fun b hb => ?_, hW⟩
  have key : ∀ b ∈ V₀.blocks, ((LeanHeap.ofList lS b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ lS, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList lS b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V₀] at hq

/-- Every object of the heap is one of the four boxes. -/
theorem heap_cases {c : Nat} {o : Obj} (h : V₀.heap c = some o) : o.2.refs = [] := by
  by_cases e1 : c = 0x400
  · subst e1; cases h; rfl
  by_cases e2 : c = 0x40
  · subst e2; cases h; rfl
  by_cases e3 : c = 0x80
  · subst e3; cases h; rfl
  by_cases e4 : c = 0x100
  · subst e4; cases h; rfl
  have b1 : (c == 0x400) = false := beq_false_of_ne e1
  have b2 : (c == 0x40) = false := beq_false_of_ne e2
  have b3 : (c == 0x80) = false := beq_false_of_ne e3
  have b4 : (c == 0x100) = false := beq_false_of_ne e4
  simp [V₀, lS, LeanHeap.ofList, List.lookup, b1, b2, b3, b4] at h

/-- After `X`'s free. -/
def V₁ : AllocView := V₀.freeObj 0x400
/-- After `Y`'s. -/
def V₂ : AllocView := V₁.freeObj 0x40
/-- After `Z`'s. -/
def V₃ : AllocView := V₂.freeObj 0x80

theorem wf₁ {rd : ByteReader} (hV : V₀.WF A rd) : V₁.WF A rd :=
  hV.freeObj (n := 16) (by decide) (fun c oc h => by rw [heap_cases h]; exact List.not_mem_nil)
    fun _ _ => rfl

theorem wf₂ {rd : ByteReader} (hV : V₀.WF A rd) : V₂.WF A (setRcBytes rd 0) :=
  (wf₁ hV).freeObj (n := 16) (by decide)
    (fun c oc h => by
      have h' : V₀.heap c = some oc := by
        simp only [V₁, AllocView.freeObj, LeanHeap.erase] at h; split at h
        · cases h
        · exact h
      rw [heap_cases h']; exact List.not_mem_nil)
    fun x hx => setRcBytes_writes rd 0 x (by omega)

/-- The threads' references: the other thread's to `X`, `Z` and `W`, the
call's to `Y`. -/
def held₀ : Nat → Nat := heldOf [(0x400, 1), (0x40, 1), (0x80, 1), (0x100, 1)]
/-- The call's: `Y`. -/
def mine₀ : Nat → Nat := heldOf [(0x40, 1)]
/-- After its test: none. -/
def mine₁ : Nat → Nat := fun q => mine₀ q - single 0x40 q

theorem mine₁_zero (q : Nat) : mine₁ q = 0 := by
  by_cases h : q = 0x40
  · subst h; decide
  · have hb : (q == 0x40) = false := beq_false_of_ne h
    simp [mine₁, mine₀, heldOf, List.lookup, hb]

/-- `held` after the starts of `X` and `Y`. -/
def held₂ : Nat → Nat := fun q => held₀ q - single 0x400 q
def held₄ : Nat → Nat := fun q => held₂ q - single 0x40 q
/-- After the other thread's increment of `W`. -/
def held₇ : Nat → Nat := fun q => held₄ q + (fun q => if q = 0x100 then 1 else 0) q - (fun _ => 0) q
/-- After `Z`'s start too. -/
def held₈ : Nat → Nat := fun q => held₇ q - single 0x80 q

/-- The empty run. -/
def e : DelRun := ⟨none, [], none⟩

/-- At entry: no deletion in progress, the call holding `Y`. -/
def σ₀ (rd : ByteReader) : RunState :=
  ⟨⟨V₀, rd, held₀, [], [], [], [], [], [], []⟩, mine₀, fun _ => False, fun _ => False, none⟩
/-- After the call's test of `Y` at `-1`: its release open. -/
def σ₁ (rd : ByteReader) : RunState :=
  ⟨{ (σ₀ rd).g with pend := .release tid 0x40 :: (σ₀ rd).g.pend }, fun q => (σ₀ rd).mine q - single 0x40 q,
    (σ₀ rd).mineTok, (σ₀ rd).hfTok, (σ₀ rd).callWin⟩
/-- After the other thread's start of `X`'s deletion. -/
def σ₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₀, rd, held₂, [], [0x400], [⟨some (0x400, 0), [], none⟩], [], [], [], [.release tid 0x40]⟩,
    mine₁, fun _ => False, fun _ => False, none⟩
/-- After `X`'s free: its run empty. -/
def σ₃ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, rd, held₂, [], [], [e], [], [], [], [.release tid 0x40]⟩, mine₁, fun _ => False, fun _ => False, none⟩
/-- After the call's deletion start on `Y`: its run pushed, at `0`. -/
def σ₄ (rd : ByteReader) : RunState :=
  ⟨⟨V₁, setRcBytes rd 0, held₄, [], [0x40], [⟨some (0x40, 0), [], none⟩, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩
/-- After `Y`'s free: two empty runs, the call's at `0`. -/
def σ₅ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, held₄, [], [], [e, e], [], [], [], []⟩, mine₁, fun _ => False, fun _ => False, none⟩
/-- After the other thread's finish of `X`'s deletion, at run `1`. -/
def σ₆ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, held₄, [], [], [e], [], [], [], []⟩, mine₁,
      fun _ => False, fun _ => False, none⟩
/-- After the other thread's increment of `W`, persistent: its count
kept, the threads' references one more. -/
def σ₇ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, held₇, [], [], [e], [], [], [], []⟩, mine₁,
      fun _ => False, fun _ => False, none⟩
/-- After the other thread's start of `Z`'s deletion: pushed, the call's
run at `1`. -/
def σ₈ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, held₈, [], [0x80], [⟨some (0x80, 0), [], none⟩, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩
/-- After `Z`'s free. -/
def σ₉ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, held₈, [], [], [e, e], [], [], [], []⟩, mine₁, fun _ => False, fun _ => False, none⟩
/-- After the finish of `Z`'s deletion, at run `0`: the call's back at `0`. -/
def σ₁₀ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, held₈, [], [], [e], [], [], [], []⟩, mine₁,
      fun _ => False, fun _ => False, none⟩

/-! ## The prefix -/

/-- **The call's test of `Y`** (`OwnRel.check`): the release opens. -/
theorem checkY (rd : ByteReader) (hV : V₀.WF A rd) :
    OwnRel A tid (fun _ => 0) [] (.check 0x40 (-1)) (fun _ => 0) (fun _ => 0) (σ₀ rd) (σ₁ rd) :=
  OwnRel.check_avail (o := box (-1)) (by decide) (by simp [GState.releasers, σ₀])
    List.not_mem_nil rfl (hV.countWordAt rfl) (by decide) (by decide) (show 1 ≤ mine₀ 0x40 by decide)
    (.root (.inl (by simp [σ₀, mine₀, heldOf]))) (GState.callIdle_nil rfl) (fun _ h => by
      simp [GState.writers, σ₀] at h) rfl

theorem σ₁_eq (rd : ByteReader) : σ₁ rd = ⟨⟨V₀, rd, held₀, [], [], [], [], [], [], [.release tid 0x40]⟩,
    mine₁, fun _ => False, fun _ => False, none⟩ := rfl

/-- **The other thread starts `X`'s deletion.** -/
theorem startX (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tE 0x400) (single 0x400) (σ₁ rd).g (σ₂ rd).g :=
  .start (a := 0x400) (o := box 1) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) (show held₀ 0x400 = 1 by decide) (fun _ h => by cases h) (fun _ => rfl)
    (hV.countWordAt rfl) ⟨16, show (0x400, 16) ∈ V₀.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

/-- **It frees `X`**: its run empty. -/
theorem freeX (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.free 0 tE 0x400) (fun _ => 0) (σ₂ rd).g (σ₃ rd).g :=
  .free (k := 0) (r := ⟨some (0x400, 0), [], none⟩) (o := box 1) rfl rfl rfl rfl rfl
    ((hV.1.objAt rfl).delFreeRead 0) ⟨16, show (0x400, 16) ∈ V₀.blocks by decide⟩
    (fun _ _ => ⟨nofun, nofun⟩) ⟨box 1, 16, rfl, show (0x400, 16) ∈ V₀.blocks by decide, rfl, fun _ _ => rfl⟩ rfl rfl rfl rfl rfl

theorem heldY : held₂ 0x40 = 1 := by decide

/-- `Y`'s header bytes past its count, which the start's write leaves. -/
theorem headY {rd : ByteReader} (hV : V₀.WF A rd) : DelHead (setRcBytes rd 0) 0x40 (box (-1)) := by
  have hd : DelHead rd 0x40 (box (-1)) := (hV.1.objAt (show V₀.heap 0x40 = some (box (-1)) from rfl)).delHead
  intro i hi
  rw [setRcBytes_writes rd 0 _ (.inr (by simp only [Layout.offOther]; omega))]
  exact hd i hi

/-- **The call's deletion starts at `Y`** (`OwnDelStart`), its run pushed
at `0`, the release consumed. -/
theorem startY (rd : ByteReader) (hV : V₀.WF A rd) :
    OwnDelStart A tid 0x40 (single 0x40) (fun _ => 0) (σ₃ rd) (σ₄ rd) :=
  .start (o := box (-1)) (List.mem_singleton_self _) rfl (by decide) (GState.callIdle_nil rfl)
    (.start (a := 0x40) (o := box (-1)) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
      (by decide) heldY (fun _ h => by cases h) (fun _ => rfl) ((wf₁ hV).countWordAt rfl)
      ⟨16, show (0x40, 16) ∈ V₁.blocks by decide⟩ rfl (setRcBytes_writes rd 0)
      (fun _ => setRcBytes_at rd 0) (fun h => absurd h (by decide)) rfl rfl rfl rfl rfl)
    rfl rfl rfl (show ([] : List PendingOp) = [PendingOp.release tid 0x40].erase (.release tid 0x40) by decide)
    rfl rfl rfl rfl rfl

/-- **The call frees `Y`** (`OwnDelLoop`, `free` at run `0`): two empty
runs, the call's at `0`. -/
theorem freeY (rd : ByteReader) (hV : V₀.WF A rd) :
    OwnDelLoop A tid 0 (.free 0 tid 0x40) (σ₄ rd) (σ₅ rd) :=
  .step rfl rfl rfl
    (.free (k := 0) (r := ⟨some (0x40, 0), [], none⟩) (o := box (-1)) rfl rfl rfl rfl rfl
      ⟨(hV.1.objAt (show V₀.heap 0x40 = some (box (-1)) from rfl)).2.1, fun _ => headY hV, trivial⟩
      ⟨16, show (0x40, 16) ∈ V₁.blocks by decide⟩ (fun _ _ => ⟨nofun, nofun⟩)
      ⟨box (-1), 16, rfl, show (0x40, 16) ∈ V₁.blocks by decide, rfl, fun _ _ => rfl⟩
      rfl rfl rfl rfl rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The other threads' edges, as `OtherStepT` steps -/

section Env

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- An `OtherStepT` step of a state with no marking, no writer, an empty
ledger, the call holding nothing and its tokens none: the step keeps the
operations in flight and the objects their lenders hang from, consumes at
most what the threads hold beside the parked references, produces
nothing, changes only objects its deletion reaches, and only shrinks the
heap. -/
theorem envTG {c p : Nat → Nat} {s s' : RunState}
    (step : EnvStepX A Ψ Q P (fun _ => 0) c p s.g s'.g)
    (hm : s.g.marks = []) (hm' : s'.g.marks = []) (hp' : s'.g.pend = s.g.pend)
    (hw : s.g.writers = []) (hpk : s.g.PendKept s'.g)
    (hL : s.g.L = []) (hL' : s'.g.L = []) (hmine : s'.mine = s.mine) (hz : ∀ q, s.mine q = 0)
    (hc : ∀ q, c q + s'.g.pendHeld q ≤ s.g.held q) (htok : ∀ b, ¬ s.mineTok b)
    (htok' : ∀ b, ¬ s.hfTok b) (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hacc : ∀ x, s.g.Changed s'.g x → DelStep A c s.g s'.g ∧ DelAccess s x)
    (hshrink : ∀ x o', s'.g.V.heap x = some o' → s.g.V.heap x = some o')
    (hpacc : ∀ x, 0 < p x → OtherAccessible (fun _ => 0) s x)
    (hcw : s'.callWin = s.callWin := by rfl) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) c p s s' where
  step := step
  notCall q := by rw [GState.markHeld_nil hm', hz]; have := hc q; omega
  notPending q := by
    rw [GState.markHeld_nil hm', hz, hL]
    have := hc q; simp only [List.count_nil]; omega
  mine_eq := hmine
  access x hx := by
    rcases hx with hx | hx
    · exact .inr (.inr (.inl (hacc x hx)))
    · exact .inr (.inl (hpacc x hx))
  stores x o' y hx hlt := by
    rw [hshrink x o' hx] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  notHeld x _ _ _ _ := by rw [hz]
  visibleGain x o o' y ho ho' hlt _ _ := by
    rw [hshrink x o' ho'] at ho; cases ho; exact absurd hlt (Nat.lt_irrefl _)
  mineTok_eq := hmt
  hfTok_eq := hht
  tokens b h := by rcases h with h | h; exact absurd h (htok b); exact absurd h (htok' b)
  staleRule _ _ _ _ hne := absurd (by rw [hL, hL']) hne
  reserved _ h := absurd h (GState.not_reserved_nil hm _)
  newReserved _ h := absurd h (GState.not_reserved_nil hm' _)
  writerFrame _ h _ := by rw [hw] at h; cases h
  callMarks := by rw [hm, hm']
  pend_eq := .inl hp'
  pendFrame := hpk
  callChecks _ := by rw [hp']
  callWriters _ _ := by rw [hp']
  checkAccess _ _ h := by rw [hp'] at h; exact absurd h (Nat.lt_irrefl _)
  callWin := hcw
  callWinRec _ _ _ _ := by rw [hp']
  noCallLoan _ _ := by rw [hp']

/-- `envTG` with no operation in flight. -/
theorem envT {c : Nat → Nat} {s s' : RunState}
    (step : EnvStepX A Ψ Q P (fun _ => 0) c (fun _ => 0) s.g s'.g)
    (hm : s.g.marks = []) (hm' : s'.g.marks = []) (hp : s.g.pend = []) (hp' : s'.g.pend = [])
    (hL : s.g.L = []) (hL' : s'.g.L = []) (hmine : s'.mine = s.mine) (hz : ∀ q, s.mine q = 0)
    (hc : ∀ q, c q ≤ s.g.held q) (htok : ∀ b, ¬ s.mineTok b) (htok' : ∀ b, ¬ s.hfTok b)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hacc : ∀ x, s.g.Changed s'.g x → DelStep A c s.g s'.g ∧ DelAccess s x)
    (hshrink : ∀ x o', s'.g.V.heap x = some o' → s.g.V.heap x = some o')
    (hcw : s'.callWin = s.callWin := by rfl) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) c (fun _ => 0) s s' :=
  envTG step hm hm' (by rw [hp, hp']) (by simp [GState.writers, hp]) (GState.PendKept.of_nil hp)
    hL hL' hmine hz (fun q => by simp [GState.pendHeld, hp', hc q]) htok htok' hmt hht hacc hshrink
    (fun _ h => absurd h (Nat.lt_irrefl 0)) hcw

/-- Nothing changes where the view and the bytes stay. -/
theorem quiet {s s' : GState} (hV : s'.V = s.V) (hrd : s'.rd = s.rd) (x : Nat) : ¬ s.Changed s' x :=
  GState.not_changed hV hrd x

/-- The release record parks the call's reference to `Y`, and no lender's object. -/
theorem pendHeld_rel (g : GState) (h : g.pend = [.release tid 0x40]) (q : Nat) :
    g.pendHeld q = single 0x40 q := by
  simp [GState.pendHeld, h, PendingOp.parked, Lender.parkedAt, single]

theorem pendKept_rel {g g' : GState} (h : g.pend = [.release tid 0x40]) : g.PendKept g' := by
  intro op hop y hy
  rw [h, List.mem_singleton] at hop; subst hop
  simp [PendingOp.keptAt, PendingOp.nodes] at hy

theorem le_held₀ (q : Nat) : single 0x400 q + single 0x40 q ≤ held₀ q := by
  by_cases h1 : q = 0x400
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  · simp [single, h1, h2]

theorem le_held₂ (q : Nat) : 0 + single 0x40 q ≤ held₂ q := by
  have := le_held₀ q; simp only [held₂]; omega

/-- **The other thread's start of `X`'s deletion, an `OtherStepT` step**,
the call's release open. -/
theorem envStartX (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x400) (fun _ => 0) (σ₁ rd) (σ₂ rd) :=
  envTG (.del (startX rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl (pendKept_rel rfl) rfl rfl
    rfl mine₁_zero (fun q => by rw [pendHeld_rel _ rfl]; exact le_held₀ q) (fun _ h => h)
    (fun _ h => h) rfl rfl (fun x h => absurd h (quiet rfl rfl x)) (fun _ _ h => h)
    fun _ h => absurd h (Nat.lt_irrefl 0)

/-- **Its free of `X`, an `OtherStepT` step.** -/
theorem envFreeX (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₂ rd) (σ₃ rd) :=
  envTG (.del (freeX rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl (pendKept_rel rfl) rfl rfl
    rfl mine₁_zero (fun q => by rw [pendHeld_rel _ rfl]; exact le_held₂ q) (fun _ h => h)
    (fun _ h => h) rfl rfl
    (fun x h => by
      refine ⟨(freeX rd hV).toDelStep, ?_⟩
      have hx : x = 0x400 := by
        rcases h with h | ⟨o, -, hb⟩
        · refine Classical.byContradiction fun hne => h ?_
          show (V₀.heap.erase 0x400) x = V₀.heap x
          simp [LeanHeap.erase, hne]
        · exact absurd (fun _ _ _ => rfl) hb
      subst hx; exact .root List.mem_cons_self)
    (fun x o' h => by
      change (V₀.heap.erase 0x400) x = some o' at h
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact h)
    fun _ h => absurd h (Nat.lt_irrefl 0)

/-- **The other thread finishes `X`'s deletion at run `1`** (`finish`). -/
theorem finX (rd : ByteReader) : DelStepAt A (.finish 1 tE) (fun _ => 0) (σ₅ rd).g (σ₆ rd).g :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

theorem envFinX (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₅ rd) (σ₆ rd) :=
  envT (.del (finX rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

/-- **`envT` needs `hcw`**: main's statement, with no premise on the
post-state's window, fails at `finX`'s step with the post-state's token
set (`0x777`). Every old hypothesis reads only the global state, the
call's references or its tokens, all as at `σ₆`, while `OtherStepT`'s
trusted frame `callWin` asks the token kept. -/
theorem envT_needs_hcw (rd : ByteReader) :
    ¬ ∀ {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} {c : Nat → Nat} {s s' : RunState},
      EnvStepX A Ψ Q P (fun _ => 0) c (fun _ => 0) s.g s'.g →
      s.g.marks = [] → s'.g.marks = [] → s.g.pend = [] → s'.g.pend = [] →
      s.g.L = [] → s'.g.L = [] → s'.mine = s.mine → (∀ q, s.mine q = 0) →
      (∀ q, c q ≤ s.g.held q) → (∀ b, ¬ s.mineTok b) → (∀ b, ¬ s.hfTok b) →
      s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      (∀ x, s.g.Changed s'.g x → DelStep A c s.g s'.g ∧ DelAccess s x) →
      (∀ x o', s'.g.V.heap x = some o' → s.g.V.heap x = some o') →
      OtherStepT A Ψ Q P tid cw (fun _ => 0) c (fun _ => 0) s s' := fun h => by
  have := (h (Ψ := []) (Q := fun _ => False) (P := fun _ => False) (cw := fun _ => False)
    (s := σ₅ rd) (s' := { σ₆ rd with callWin := some 0x777 })
    (.del (finX rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h).callWin
  simp [σ₅] at this

/-- **`envTG` needs `hcw`**: main's `envT` follows from main's `envTG` as
the branch's does from the branch's, so `envT_needs_hcw` refutes it. -/
theorem envTG_needs_hcw (rd : ByteReader) :
    ¬ ∀ {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop} {c p : Nat → Nat} {s s' : RunState},
      EnvStepX A Ψ Q P (fun _ => 0) c p s.g s'.g →
      s.g.marks = [] → s'.g.marks = [] → s'.g.pend = s.g.pend →
      s.g.writers = [] → s.g.PendKept s'.g →
      s.g.L = [] → s'.g.L = [] → s'.mine = s.mine → (∀ q, s.mine q = 0) →
      (∀ q, c q + s'.g.pendHeld q ≤ s.g.held q) → (∀ b, ¬ s.mineTok b) →
      (∀ b, ¬ s.hfTok b) → s'.mineTok = s.mineTok → s'.hfTok = s.hfTok →
      (∀ x, s.g.Changed s'.g x → DelStep A c s.g s'.g ∧ DelAccess s x) →
      (∀ x o', s'.g.V.heap x = some o' → s.g.V.heap x = some o') →
      (∀ x, 0 < p x → OtherAccessible (fun _ => 0) s x) →
      OtherStepT A Ψ Q P tid cw (fun _ => 0) c p s s' := fun h =>
  envT_needs_hcw rd fun step hm hm' hp hp' hL hL' hmine hz hc htok htok' hmt hht hacc hshrink =>
    h step hm hm' (by rw [hp, hp']) (by simp [GState.writers, hp]) (GState.PendKept.of_nil hp)
      hL hL' hmine hz (fun q => by simp [GState.pendHeld, hp', hc q]) htok htok' hmt hht hacc hshrink
      (fun _ h => absurd h (Nat.lt_irrefl 0))

/-- `W`. -/
abbrev bW : Obj := box 0

/-- `W`'s view after `X`'s and `Y`'s frees: `Z` and `W` alone. -/
theorem heap₂ : V₂.heap = LeanHeap.ofList [(0x80, box 1), (0x100, bW)] := by
  funext c
  by_cases e1 : c = 0x400
  · subst e1; rfl
  by_cases e2 : c = 0x40
  · subst e2; rfl
  have b1 : (c == 0x400) = false := beq_false_of_ne e1
  have b2 : (c == 0x40) = false := beq_false_of_ne e2
  simp [V₂, V₁, V₀, AllocView.freeObj, LeanHeap.erase, lS, LeanHeap.ofList, List.lookup, e1, e2,
    b1, b2]

theorem held₇_eq : held₇ = heldOf [(0x80, 1), (0x100, 2)] := by
  funext q
  simp only [held₇, held₄, held₂, held₀, heldOf, List.lookup, single]
  by_cases h1 : q = 0x400
  · subst h1; decide
  by_cases h2 : q = 0x40
  · subst h2; decide
  by_cases h3 : q = 0x80
  · subst h3; decide
  by_cases h4 : q = 0x100
  · subst h4; decide
  have b1 : (q == 0x400) = false := beq_false_of_ne h1
  have b2 : (q == 0x40) = false := beq_false_of_ne h2
  have b3 : (q == 0x80) = false := beq_false_of_ne h3
  have b4 : (q == 0x100) = false := beq_false_of_ne h4
  simp [b1, b2, b3, b4, h1, h2, h4]

/-- The counts balance after the increment. -/
theorem inv₇ (rd : ByteReader) : (σ₇ rd).g.Inv := by
  refine ⟨?_, fun a h => by cases h⟩
  show GlobalCount V₂.heap held₇ [] []
  rw [heap₂, held₇_eq]
  exact globalCount_of_check (by decide)

/-- The increment of a persistent count leaves it (`incRefN`). -/
theorem incW : incRefN (bW).1.rc 1 = (bW).1.rc := by decide

/-- **Another thread increments `W`**, persistent (`EnvStepX.prim`,
`PrimX.incRefN`): the count and the bytes kept, the threads' references
one more, the deletion list left. -/
theorem keepStep (rd : ByteReader) (hV : V₀.WF A rd) :
    EnvStepX A Ψ Q P (fun _ => 0) (fun _ => 0) (fun q => if q = 0x100 then 1 else 0)
      (σ₆ rd).g (σ₇ rd).g := by
  have hW : V₂.heap 0x100 = some (bW) := rfl
  have hword : CountWordAt A V₂ (setRcBytes rd 0) 0x100 := (wf₂ hV).countWordAt hW
  have hI : IncRefN 0x100 1 V₂ (setRcBytes rd 0) (.ok (V₂, setRcBytes rd 0)) := by
    refine ⟨bW, hW, ?_, fun _ _ => rfl, ?_⟩
    · show V₂ = { V₂ with heap := V₂.heap.setRc 0x100 (incRefN (bW).1.rc 1) }
      rw [incW, LeanHeap.setRc_self hW]
    · show BytesAt _ _ (rcBytes (incRefN bW.1.rc 1)); rw [incW]
      obtain ⟨o', ho', -, -, hb, -⟩ := hword
      rw [hW] at ho'; cases ho'; exact hb
  have hp := PrimX.incRefN (A := A) (s := (σ₆ rd).g) (a := 0x100) (n := 1) (o := bW)
    (fun h => by cases h) hW (by unfold RcRange; decide) hword
    (fun o ho hne => by change V₂.heap 0x100 = some o at ho; rw [hW] at ho; cases ho; exact absurd incW hne) (by decide)
    (.inr (by decide)) hI
  have hL : (σ₆ rd).g.L ++ List.replicate (incSkipped (bW).1.rc 1) (.skippedInc 0x100) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  exact .prim ⟨hp, rfl, rfl, inv₇ rd, rfl, rfl, rfl, rfl, rfl⟩

theorem envKeep (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun q => if q = 0x100 then 1 else 0)
      (σ₆ rd) (σ₇ rd) :=
  envTG (keepStep rd hV) rfl rfl rfl rfl (GState.PendKept.of_nil rfl) rfl rfl rfl mine₁_zero
    (fun q => by simp [GState.pendHeld, σ₇]) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) (fun _ _ h => h)
    fun x hx => by
      by_cases e : x = 0x100
      · subst e; exact .root (.inr ⟨⟨bW, rfl, rfl⟩, List.not_mem_nil⟩)
      · simp [e] at hx

theorem heldZ : held₇ 0x80 = 1 := by decide

theorem single_le_held₇ (q : Nat) : single 0x80 q ≤ held₇ q := by
  by_cases h : q = 0x80
  · subst h; rw [heldZ]; simp
  · simp [single, h]

/-- **The other thread starts `Z`'s deletion during the call's**: its run
pushed. -/
theorem startZ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tE 0x80) (single 0x80) (σ₇ rd).g (σ₈ rd).g :=
  .start (a := 0x80) (o := box 1) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) heldZ (fun _ h => by cases h) (fun _ => rfl) ((wf₂ hV).countWordAt rfl)
    ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

theorem envStartZ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun _ => 0) (σ₇ rd) (σ₈ rd) :=
  envT (.del (startZ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    single_le_held₇ (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

/-- **It frees `Z`**: the run at `0`, not the call's, replaced. -/
theorem freeZ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.free 0 tE 0x80) (fun _ => 0) (σ₈ rd).g (σ₉ rd).g :=
  .free (k := 0) (r := ⟨some (0x80, 0), [], none⟩) (o := box 1) rfl rfl rfl rfl rfl
    (((wf₂ hV).1.objAt rfl).delFreeRead 0) ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩
    (fun _ _ => ⟨nofun, nofun⟩) ⟨box 1, 16, rfl, show (0x80, 16) ∈ V₂.blocks by decide, rfl,
      fun _ _ => rfl⟩ rfl rfl rfl rfl rfl

theorem envFreeZ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₈ rd) (σ₉ rd) :=
  envT (.del (freeZ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine ⟨(freeZ rd hV).toDelStep, ?_⟩
      have hx : x = 0x80 := by
        rcases h with h | ⟨o, -, hb⟩
        · refine Classical.byContradiction fun hne => h ?_
          show (V₂.heap.erase 0x80) x = V₂.heap x
          simp [LeanHeap.erase, hne]
        · exact absurd (fun _ _ _ => rfl) hb
      subst hx; exact .root List.mem_cons_self)
    fun x o' h => by
      change (V₂.heap.erase 0x80) x = some o' at h
      simp only [LeanHeap.erase] at h; split at h
      · cases h
      · exact h

/-- **It finishes `Z`'s deletion at run `0`**: the call's run moves back
to `0`. -/
theorem finZ (rd : ByteReader) : DelStepAt A (.finish 0 tE) (fun _ => 0) (σ₉ rd).g (σ₁₀ rd).g :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

theorem envFinZ (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₉ rd) (σ₁₀ rd) :=
  envT (.del (finZ rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

end Env

/-! ## The edges at their edits -/

section Edges

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop}

/-- No run of any of these states is a release of the call's, and no
operation or marking is in flight: each edge between them leaves the
call's releases alone. -/
theorem relFrameK {s s₁ : RunState} (hp : s₁.g.pend = s.g.pend)
    (hm : s.g.marks = []) (hm' : s₁.g.marks = []) (hr : ∀ r ∈ s.g.dels, r.rel = none)
    (hr' : ∀ r ∈ s₁.g.dels, r.rel = none) : RelFrame tid s s₁ := fun a => by
  refine ⟨by rw [hp], ?_, by rw [hm, hm']⟩
  rw [List.countP_eq_zero.mpr (fun r h => by simp [hr' r h]),
    List.countP_eq_zero.mpr (fun r h => by simp [hr r h])]

theorem relFrame {s s₁ : RunState} (hp : s.g.pend = []) (hp' : s₁.g.pend = [])
    (hm : s.g.marks = []) (hm' : s₁.g.marks = []) (hr : ∀ r ∈ s.g.dels, r.rel = none)
    (hr' : ∀ r ∈ s₁.g.dels, r.rel = none) : RelFrame tid s s₁ :=
  relFrameK (by rw [hp, hp']) hm hm' hr hr'

/-- The finish of `X`'s run, at `1`: an erase past the call's run, the
cursor kept at `0`. -/
theorem edgeErase1 (rd : ByteReader) :
    EnvE_RDAt tid (.erase 1) (.del 0x40 0) (σ₅ rd) (σ₆ rd) (.del 0x40 0) :=
  ⟨0x40, 0, 0, rfl, rfl, relFrame rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [σ₆, e]),
    ⟨rfl, rfl⟩, rfl⟩

/-- The step that leaves the list: a `keep`, the cursor kept. -/
theorem edgeKeep (rd : ByteReader) :
    EnvE_RDAt tid .keep (.del 0x40 0) (σ₆ rd) (σ₇ rd) (.del 0x40 0) :=
  ⟨0x40, 0, 0, rfl, rfl, relFrame rfl rfl rfl rfl (by simp [σ₆, e]) (by simp [σ₇, e]), rfl, rfl⟩

/-- The start of `Z`'s deletion: a `push`, the cursor moved to `1`. -/
theorem edgePush (rd : ByteReader) :
    EnvE_RDAt tid .push (.del 0x40 0) (σ₇ rd) (σ₈ rd) (.del 0x40 1) :=
  ⟨0x40, 0, 1, rfl, rfl, relFrame rfl rfl rfl rfl (by simp [σ₇, e]) (by simp [σ₈, e]),
    ⟨_, rfl⟩, rfl⟩

/-- `Z`'s free: a `touch` of run `0`, not the call's, the cursor kept at `1`. -/
theorem edgeTouch0 (rd : ByteReader) :
    EnvE_RDAt tid (.touch 0) (.del 0x40 1) (σ₈ rd) (σ₉ rd) (.del 0x40 1) :=
  ⟨0x40, 1, 1, rfl, rfl, relFrame rfl rfl rfl rfl (by simp [σ₈, e]) (by simp [σ₉, e]),
    ⟨by simp [σ₈], e, rfl⟩, rfl⟩

/-- The finish of `Z`'s run, at `0`: an erase of an earlier run, the
cursor moved back to `0`. -/
theorem edgeErase0 (rd : ByteReader) :
    EnvE_RDAt tid (.erase 0) (.del 0x40 1) (σ₉ rd) (σ₁₀ rd) (.del 0x40 0) :=
  ⟨0x40, 1, 0, rfl, rfl, relFrame rfl rfl rfl rfl (by simp [σ₉, e]) (by simp [σ₁₀, e]),
    ⟨rfl, rfl⟩, rfl⟩

/-- **The sequenced run**, from the call's open release on `Y` (after the
other thread's deletion of `X` emptied its run): the call's start and
free, then the other threads' finish of `X`'s run at `1` (`erase 1`), a
step leaving the list (`keep`, another thread's increment of `W`), the start of `Z`'s deletion (`push`), its
free (`touch 0`) and its finish (`erase 0`), each an `OtherStepT` step
with the edit it makes, its cursor moved, hidden in `EnvE_RD`. -/
theorem seqRun (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base (.rel 0x40 (-1) false)) (σ₃ rd)
      [⟨true, single 0x40, fun _ => 0, σ₄ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₆ rd⟩,
        ⟨false, fun _ => 0, fun q => if q = 0x100 then 1 else 0, σ₇ rd⟩,
        ⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨false, fun _ => 0, fun _ => 0, σ₉ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₁₀ rd⟩] (.del 0x40 0) :=
  .own (.inr (.inl ⟨0x40, -1, false, rfl, rfl, startY rd hV⟩))
    (fun _ h => by simp [σ₃] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₃, PendingOp.writer?] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₃, PendingOp.writer?] at hw) <|
  .own (.inr (.inr (.inl ⟨0x40, 0, _, rfl, rfl, rfl, rfl, freeY rd hV⟩)))
    (fun _ h => by simp [σ₄] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₄] at hw) <|
  .env (envFinX rd) (.inr ⟨_, edgeErase1 rd⟩) <|
  .env (envKeep rd hV) (.inr ⟨_, edgeKeep rd⟩) <|
  .env (envStartZ rd hV) (.inr ⟨_, edgePush rd⟩) <|
  .env (envFreeZ rd hV) (.inr ⟨_, edgeTouch0 rd⟩) <|
  .env (envFinZ rd) (.inr ⟨_, edgeErase0 rd⟩) <|
  .done _ _ _

/-! ## Two equal runs at the sequenced boundary -/

/-- **The erase at the call's run is no edge**: at `σ₅`, two empty runs,
the call's at `0`, the other thread's finish (`envFinX`, an `OtherStepT`
step) is no `erase 0` edge, for any post-phase. -/
theorem boundary_erase0 (rd : ByteReader) :
    OtherStepT A Ψ Q P tid (· ∈ ([] : List Nat)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₅ rd) (σ₆ rd) ∧
      ∀ φ₁, ¬ EnvE_RDAt tid (.erase 0) (.del 0x40 0) (σ₅ rd) (σ₆ rd) φ₁ := by
  refine ⟨envFinX rd, fun φ₁ => ?_⟩
  rintro ⟨a', i, i₁, h, -, -, -, hc⟩
  cases h
  simp [DelsEdit.cursor] at hc

/-- **The same step is an `erase 1` edge**, the edit hidden in `EnvE_RD`,
and a one-step sequenced run (`SeqRD`) at the boundary. -/
theorem boundary_erase1 (rd : ByteReader) :
    OtherStepT A Ψ Q P tid (· ∈ ([] : List Nat)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₅ rd) (σ₆ rd) ∧
      EnvE_RDAt tid (.erase 1) (.del 0x40 0) (σ₅ rd) (σ₆ rd) (.del 0x40 0) ∧
      EnvE_RD tid [] (.del 0x40 0) (fun _ => 0) (fun _ => 0) (σ₅ rd) (σ₆ rd) (.del 0x40 0) ∧
      SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.del 0x40 0) (σ₅ rd)
        [⟨false, fun _ => 0, fun _ => 0, σ₆ rd⟩] (.del 0x40 0) :=
  ⟨envFinX rd, edgeErase1 rd, .inr ⟨_, edgeErase1 rd⟩,
    .env (envFinX rd) (.inr ⟨_, edgeErase1 rd⟩) (.done _ _ _)⟩

/-- **The two erases leave the same list**: the boundary's post-state is
the one either erase would give, and the call's run there is its run
before. -/
theorem boundary_same (rd : ByteReader) :
    (σ₅ rd).g.dels.eraseIdx 0 = (σ₆ rd).g.dels ∧ (σ₅ rd).g.dels.eraseIdx 1 = (σ₆ rd).g.dels ∧
      (σ₆ rd).g.dels[0]? = (σ₅ rd).g.dels[0]? :=
  ⟨rfl, rfl, rfl⟩

/-- **The whole sequenced run from entry**: the call's test of `Y`
(`OwnE_R`'s check, opening `rel 0x40 (-1) false`), the other thread's
start and free of `X` at the release phase (`EnvE_R`), then `seqRun`. -/
theorem seqFull (rd : ByteReader) (hV : V₀.WF A rd) :
    SeqRD A Ψ Q₀ Q P tid (fun _ => 0) [] (.base .idle) (σ₀ rd)
      ([⟨true, fun _ => 0, fun _ => 0, σ₁ rd⟩, ⟨false, single 0x400, fun _ => 0, σ₂ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₃ rd⟩] ++
      [⟨true, single 0x40, fun _ => 0, σ₄ rd⟩, ⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₆ rd⟩,
        ⟨false, fun _ => 0, fun q => if q = 0x100 then 1 else 0, σ₇ rd⟩,
        ⟨false, single 0x80, fun _ => 0, σ₈ rd⟩, ⟨false, fun _ => 0, fun _ => 0, σ₉ rd⟩,
        ⟨false, fun _ => 0, fun _ => 0, σ₁₀ rd⟩]) (.del 0x40 0) :=
  .own (.inl ⟨.idle, .rel 0x40 (-1) false, rfl, rfl, .inr (.inl ⟨0x40, -1, false, rfl, rfl, checkY rd hV⟩)⟩)
    (fun _ h => by simp [σ₀] at h) (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₀] at hw)
    (fun ⟨_, hw, _⟩ => by simp [GState.writers, σ₀] at hw) <|
  .env (envStartX rd hV) (.inl ⟨_, _, rfl, rfl, rfl,
      relFrameK rfl rfl rfl (by simp [σ₁, σ₀]) (by simp [σ₂])⟩) <|
  .env (envFreeX rd hV) (.inl ⟨_, _, rfl, rfl, rfl,
      relFrameK rfl rfl rfl (by simp [σ₂]) (by simp [σ₃, e])⟩) <|
  seqRun rd hV

end Edges

end LeanObjectModelTests.OwnDelSeq
