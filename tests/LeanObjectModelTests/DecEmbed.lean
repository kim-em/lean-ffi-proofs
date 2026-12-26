/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.DecGrammar

/-!
# Tests for the decimal split path's embedding (OP3-5-WRITERS-DEC)

`LeanObjectModel/DecEmbed.lean`'s cut well-formedness, at the fill
bracket: between the fill destination's adoption and its writer's start
the layout exempts the destination (`DecLaid`), and the exemption does
work.
- **At every such cut of positive size the plain layout fails**
  (`DecLaid.not_laid`): the destination is the call's, so visible, and
  its size word is its length while its modelled body is empty; so
  every own edge adopting a fill of positive size from a well-formed cut
  reaches a cut where `DecLaid` holds and `RunState.Laid` does not
  (`fillAlloc_cut`).
- **Real runs reach one**: every expansion of `3 * 10^4000`'s skeleton
  adopts a fill of positive size (`decSkel_padded`, in the grammar's
  tests), so every `DecTraceOn` trace at that value passes such an edge.
- **A concrete cut**: `lean_alloc_array(2, 2)`'s destination before its
  stores, held by the call alone: `DecLaid` holds and `RunState.Laid`
  does not.
A whole concrete trace from a `DecEntry` state (a big `Nat` of at least
160 limbs) to that cut is thousands of concrete edges and is not built.
-/

namespace LeanObjectModel.DecEmbedTests

open LeanObjectModel

/-- **At a cut whose fill destination is adopted at a positive size, the
plain layout fails.** -/
theorem DecLaid.not_laid {A : AddrProfile} {hf : Nat → Nat} {cur : DecCursor} {s : RunState}
    {d n : Nat} (hL : DecLaid A hf cur s) (hfill : cur.fill = some (.allocated d n)) (hn : 0 < n)
    (hn' : n < 2 ^ 64) (hinv : s.g.Inv) : ¬ s.Laid A hf := by
  intro hlaid
  obtain ⟨hV, hx, hw⟩ := hL
  have hdE : d ∈ cur.exempt := DecCursor.mem_exempt.2 ⟨n, hfill⟩
  obtain ⟨h, cap, -, hb, -⟩ := hV.2 d hdE
  have hex := hx d hdE
  have hvis : Visible hf s d := .root (.inl (by rw [hex.mine]; omega))
  have hobj := hlaid.1.objAt hb (by
    rintro (hD | hv)
    · exact hex.notD hinv hD
    · exact hv hvis)
  obtain ⟨-, -, -, hsz, -⟩ := hobj
  have hwn := hw d n hfill
  have := WordAt.unique hsz hwn (by simp) hn'
  simp at this; omega

/-- **An own step of the call's keeps the global invariant**, arm by arm,
from the invariant and the deletion shape before it: the step's own
invariant lemma, with no discipline after the step and no premise on the
call's get window. -/
theorem ownStepS_inv {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat}
    {cw : Nat → Prop} [DecidablePred cw] {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hinv : s.g.Inv) (hsh : s.g.DelShape) :
    s'.g.Inv := by
  have leg : ∀ {s s' : RunState}, s.g.Inv → OwnStepM A Ψ Q₀ Q hf c p s s' → s'.g.Inv :=
    fun hinv hm => (hm.facts_or hinv).elim (·.inv) (·.step.inv hinv)
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact leg hinv (.prim step.envPrim stQ consumed mine access mineTok hfTok idle)
  | alloc step => exact step.inv hinv
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact leg hinv (.update step own priv consumed mine mineTok hfTok idle keeps)
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact leg hinv (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq
      producedEq consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt
      stutter mineTok hfTok idle pend)
  | refx h => exact leg hinv (.refx h)
  | walk step => exact step.inv hinv
  | check step => exact step.toPendStep.inv hinv
  | land step => exact step.inv
  | staleSkip step => exact step.envStale.inv
  | writer step => exact step.toPendStep.inv hinv
  | writerSettle step => exact step.inv hinv hsh
  | writerLand step => exact step.inv
  | get g => obtain ⟨_, _, hx⟩ := g.step; exact hx.toPendStep.inv hinv

/-- **An own edge of the release grammar keeps the global invariant**
(`ownStepS_inv`, and the release steps' `OwnRel.check_inv`,
`OwnRel.commit_inv`, `OwnRel.final_inv`). -/
theorem ownE_R_inv {A : AddrProfile} {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat}
    {hf c p : Nat → Nat} {W : List Nat} {φ φ₁ : PhaseR} {s s₁ : RunState}
    (e : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s₁ φ₁) (hinv : s.g.Inv) (hsh : s.g.DelShape) :
    s₁.g.Inv := by
  rcases e with ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩
  · exact ownStepS_inv hs hinv hsh
  · exact hr.check_inv hinv
  · exact hr.commit_inv hinv
  · exact hr.final_inv

/-- **The bracketed layout after an own edge reaching a fill bracket**,
from the discipline before the edge only: `DecCutWF.own_core`'s layout
part, the one use of the discipline after the edge (`DecStep.exempt_hidden`,
for a fill destination exempt before the edge) replaced by the bracket
after it, which the writer's start (the only action leaving an adopted
fill) does not reach. -/
theorem fillAlloc_laid {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}
    {tid a : Nat} {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {x x' : PhaseR × DecCursor}
    {d n : Nat} (hI : DecInv Q hf tid a W x s) (hw : DecCutWF A Q hf W x.2 s)
    (h : DecOwnE A Ψ Q Q tid a hf W x c p s s' x') (hfill : x'.2.fill = some (.allocated d n)) :
    DecLaid A hf x'.2 s' := by
  have hI := hI.toDecInvCore
  obtain ⟨φ, cur⟩ := x
  obtain ⟨φ', cur'⟩ := x'
  obtain ⟨hown, hstep⟩ := h
  obtain ⟨hd, hL, -⟩ := hw
  have key := DecStep.exempt_after hI hown hstep hL
  obtain ⟨hV, -, -⟩ := hL
  have hidden : ∀ b, b ∈ cur.exempt → (s'.g.V.heap b).isSome → b ∉ s'.g.D →
      Visible hf s' b → b ∈ cur'.exempt := by
    intro b hb _ _ _
    obtain ⟨n₀, hf₀⟩ := DecCursor.mem_exempt.1 hb
    obtain ⟨r, hrest⟩ := hI.alloc _ _ hf₀
    simp only at hrest
    rcases hstep.2 with ⟨act, hr, hop⟩ | ⟨-, -, e, -⟩
    · rw [hrest] at hr
      obtain ⟨rfl, -⟩ := List.cons.inj hr
      obtain ⟨-, -, -, -, -, -, _, _, -, hf₁, -⟩ := hop
      simp only at hfill
      rw [hfill] at hf₁
      cases hf₁
    · simp only at e; rw [e]; exact hb
  refine ⟨⟨?_, fun d hd => ?_⟩, fun d hd => ?_, fun d n e => (key d n e).2.2⟩
  · exact OwnE_R.laidY hown hd (fun _ h => h) (fun _ h h' => absurd h h') hV.1
      hidden (DecStep.fresh_laid hI hown hstep hV.1)
      (fun w hw hrec b _ _ hv hnv hne => absurd (DecStep.finish_only hI hown hstep w hw hrec b hv hnv) hne)
  · obtain ⟨n, e⟩ := DecCursor.mem_exempt.1 hd; exact (key d n e).1
  · obtain ⟨n, e⟩ := DecCursor.mem_exempt.1 hd; exact (key d n e).2.1

/-- **Every own edge reaching a fill bracket of positive size** from a
well-formed cut reaches one where the bracketed layout holds and the plain
one does not. The edge may be taken with the call's get window open: the
proof reads the discipline before the edge only (`fillAlloc_laid`,
`ownE_R_inv`). -/
theorem fillAlloc_cut {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}
    {tid a : Nat} {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {x x' : PhaseR × DecCursor}
    {d n : Nat} (hI : DecInv Q hf tid a W x s) (hw : DecCutWF A Q hf W x.2 s)
    (h : DecOwnE A Ψ Q Q tid a hf W x c p s s' x') (hfill : x'.2.fill = some (.allocated d n))
    (hn : 0 < n) (hn' : n < 2 ^ 64) : DecLaid A hf x'.2 s' ∧ ¬ s'.Laid A hf :=
  have hL := fillAlloc_laid hI hw h hfill
  ⟨hL, DecLaid.not_laid hL hfill hn hn' (ownE_R_inv h.1 hw.1.inv hw.1.deletions)⟩

/-- So every `DecTraceOn` trace at `3 * 10^4000` adopts a fill of positive
size: its word expands the skeleton, which pads a remainder leaf. -/
example (w : List DecAct) (h : DecExpands (3 * 10 ^ 4000) w) :
    ∃ n, 0 < n ∧ DecAct.fillAlloc n ∈ w :=
  let ⟨n, hn, hm⟩ := LeanObjectModel.DecGrammarTests.decSkel_padded
  ⟨n, hn, LeanObjectModel.DecGrammarTests.DecEvsExp.fillAlloc_mem h hm⟩

namespace FillCut

private abbrev A : AddrProfile := .aarch64_va48

/-- The fill destination just adopted by `lean_alloc_array(2, 2)`: an
empty, unmarked array of capacity 2 at count 1. -/
def arr : Obj := (⟨1, 0, 0, Layout.tagArray⟩, .array 2 [])

def l : List (Nat × Obj) := [(0x40, arr)]

def V : AllocView := ⟨.ofList l, [], [(0x40, arr.extent)]⟩

/-- The bytes the runtime has written: the empty array's encoding, its
size word already 2. -/
def rd : ByteReader := fun x => if x = 0x40 + Layout.offSize then some 2 else readerOf l x

def s : RunState := ⟨⟨V, rd, fun q => if q = 0x40 then 1 else 0, [], [], [], [], [], [], []⟩,
  fun q => if q = 0x40 then 1 else 0, fun _ => False, fun _ => False, none⟩

example : ObjAt A (readerOf l) 0x40 arr := by decide
example : ¬ ObjAt A rd 0x40 arr := by decide
example : WordAt rd (0x40 + Layout.offSize) 2 := by decide
example : WritesOnly (readerOf l) rd (0x40 + Layout.offSize) 8 := by
  intro x hx; simp only [rd]; split <;> first | omega | rfl

theorem visible : Visible (fun _ => 0) s 0x40 := .root (.inl (by decide))

theorem mem {a : Nat} {o : Obj} (ha : LeanHeap.ofList l a = some o) : a = 0x40 ∧ o = arr := by
  have := mem_of_lookup_eq_some ha
  simpa [l] using this

/-- **Laid out but for the fill destination**: every separation and
allocator clause holds, and the destination is exempt from encoding. -/
theorem laidOff_but : V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible (fun _ => 0) s b ∨ b = 0x40) rd := by
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  have hW : rd.Within A :=
    (HeapListOK.readerOf_within (A := A) (l := l) (by decide)).of_agree (p := 0x40 + Layout.offSize) (n := 1)
      (fun x hx => by simp only [rd]; split <;> first | omega | rfl) (by decide)
  refine ⟨⟨fun a o ha hX => ?_, fun a o ha => ?_, fun a b oa ob ha hb' hne => ?_⟩,
    List.nodup_nil, by simp [V], by simp [V], fun b hbm => ?_, hW⟩
  · obtain ⟨rfl, rfl⟩ := mem ha
    exact absurd (.inr (.inr rfl)) hX
  · obtain ⟨rfl, rfl⟩ := mem ha
    decide
  · obtain ⟨rfl, rfl⟩ := mem ha
    obtain ⟨rfl, rfl⟩ := mem hb'
    exact absurd rfl hne
  · obtain ⟨k1, k2, k3⟩ := key b hbm
    unfold AllocView.BlockOK
    refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup_eq_some hc) hne, fun q hq => ?_, k3⟩
    · cases hH : LeanHeap.ofList l b.1 with
      | none => rw [hH] at k1; cases k1
      | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
    · simp [V] at hq

/-- **Not laid out without the exception**: the destination is visible
(the call holds it), and no bytes with its size word 2 encode the empty
array. -/
theorem not_laidOff : ¬ V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible (fun _ => 0) s b) rd := fun h =>
  absurd (h.1.objAt (a := 0x40) (o := arr) rfl (by
    rintro (hD | hv)
    · cases hD
    · exact hv visible)) (by decide)

/-- The cursor at the cut: the fill destination adopted at 0x40, size 2. -/
def cur : DecCursor := ⟨[.fillStart, .fillStore, .fillStore, .fillFinish], none, none, none,
  some (.allocated 0x40 2)⟩

/-- The call holds the destination alone. -/
theorem excl : CallExcl s 0x40 where
  obj := ⟨arr, rfl, rfl⟩
  mine := rfl
  held := rfl
  noNeg _ h := by cases h
  notRes := GState.not_reserved_nil (g := s.g) rfl _

/-- **The concrete cut**: the bracketed layout holds, the plain one does not. -/
theorem cut : DecLaid A (fun _ => 0) cur s ∧ ¬ s.Laid A (fun _ => 0) := by
  refine ⟨⟨⟨?_, fun x hx => ?_⟩, fun x hx => ?_, fun d n h => ?_⟩, not_laidOff⟩
  · exact laidOff_but.mono fun b hb => by
      rcases hb with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (List.mem_singleton.mpr h))
  · rw [show cur.exempt = [0x40] from rfl, List.mem_singleton] at hx
    subst hx
    exact ⟨_, _, readerOf l, rfl, fun y hy => by simp only [s, rd]; split <;> first | omega | rfl,
      by decide, fun _ _ h => by cases h⟩
  · rw [show cur.exempt = [0x40] from rfl, List.mem_singleton] at hx
    subst hx; exact excl
  · simp only [cur, Option.some.injEq, DecFill.allocated.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    decide

end FillCut

end LeanObjectModel.DecEmbedTests
