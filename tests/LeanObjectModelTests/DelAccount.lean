/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.OwnDelSeq

/-!
# Tests for `DelAccount`: the account of the call's split deletion

- **Three equal runs, two spines** (`spines_differ`, `spines_erase_eq`,
  `account_three`): from `OwnDelSeq`'s cut after the call's start on `Y`,
  the call frees `Y`; another thread starts `Z`'s deletion (a push, the
  call's run moved to `1`) and frees `Z`, leaving three equal empty runs
  with the call's in the middle; the other thread's finish of one of the
  outer two is one merged step, which the sequencing admits as the erase of
  run `0` (the cursor moved to `0`) or of run `2` (the cursor kept at `1`);
  the call then exits at its cursor. The two walks over this one trace have
  different spines, equal once erased, so their accounts agree at every
  cut (`DelWalk.account_erase`).
- **A free, then a reuse of the address** (`address_reused`,
  `address_statement_fails`, `lifetime_statement`, `free_charged`,
  `lifetimes_two`): from the same cut, the call frees `Y` at `0x40`;
  another thread allocates the block at `0x40` (`AllocStep.alloc`) and
  adopts it as a fresh box `Y'` (`AllocStep.adopt`); the call exits. `Y'`
  is in the final heap at `Y`'s address, so "no address the call frees is
  in the final heap" fails, while "no lifetime the call frees is live at
  the final cut" holds: the free is charged to `⟨0x40, 0⟩`, `Y'`'s lifetime
  is `⟨0x40, 3⟩`. (The allocator steps leave the bytes: the model's
  allocation may, and the account reads heap presence alone.)
- **A retirement is a death** (`retire_death`): from the same cut, after
  the call's free of `Y`, another thread retires `Z` (`AllocStep.retire`),
  an `OtherStepT` step the walk admits (`walkK`); `Z`'s lifetime
  `⟨0x80, 0⟩` ends there, `liveAt` `none` after it.
-/

namespace LeanObjectModelTests.DelAccount

open LeanObjectModel
open LeanObjectModelTests.OwnDelSeq
open LeanObjectModelTests.RelySteps (box setRcBytes)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Three equal runs -/

section Three

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- After the other thread's start of `Z` at `σ₅`: pushed, the call's run
at `1`, the other thread's emptied run of `X` at `2`. -/
def τ₆ (rd : ByteReader) : RunState :=
  ⟨⟨V₂, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [0x80],
      [⟨some (0x80, 0), [], none⟩, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After `Z`'s free: three equal empty runs, the call's in the middle. -/
def τ₇ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e, e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the other thread's finish of an outer run: two empty runs. -/
def τ₈ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's exit. -/
def τ₉ (rd : ByteReader) : RunState :=
  ⟨⟨V₃, setRcBytes rd 0, fun q => held₄ q - single 0x80 q, [], [], [e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

theorem held₄Z : held₄ 0x80 = 1 := by decide

theorem single_le_held₄ (q : Nat) : single 0x80 q ≤ held₄ q := by
  by_cases h : q = 0x80
  · subst h; rw [held₄Z]; simp
  · simp [single, h]

theorem startZ₅ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tE 0x80) (single 0x80) (σ₅ rd).g (τ₆ rd).g :=
  .start (a := 0x80) (o := box 1) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩)
    (by decide) held₄Z (fun _ h => by cases h) (fun _ => rfl) ((wf₂ hV).countWordAt rfl)
    ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩ rfl (fun _ _ => rfl) (fun h => absurd rfl h)
    (fun _ => rfl) rfl rfl rfl rfl rfl

theorem envStartZ₅ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun _ => 0) (σ₅ rd) (τ₆ rd) :=
  envT (.del (startZ₅ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    single_le_held₄ (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

theorem freeZ₆ (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.free 0 tE 0x80) (fun _ => 0) (τ₆ rd).g (τ₇ rd).g :=
  .free (k := 0) (r := ⟨some (0x80, 0), [], none⟩) (o := box 1) rfl rfl rfl rfl rfl
    (((wf₂ hV).1.objAt rfl).delFreeRead 0) ⟨16, show (0x80, 16) ∈ V₂.blocks by decide⟩
    (fun _ _ => ⟨nofun, nofun⟩) ⟨box 1, 16, rfl, show (0x80, 16) ∈ V₂.blocks by decide, rfl,
      fun _ _ => rfl⟩ rfl rfl rfl rfl rfl

theorem envFreeZ₆ (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (τ₆ rd) (τ₇ rd) :=
  envT (.del (freeZ₆ rd hV).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine ⟨(freeZ₆ rd hV).toDelStep, ?_⟩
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

/-- The other thread's finish of an outer run: one merged step. -/
theorem finOuter (rd : ByteReader) : DelStepAt A (.finish 0 tE) (fun _ => 0) (τ₇ rd).g (τ₈ rd).g :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

theorem envFinOuter (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (τ₇ rd) (τ₈ rd) :=
  envT (.del (finOuter rd).toDelStep rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun _ => Nat.zero_le _) (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => absurd h (quiet rfl rfl x)) fun _ _ h => h

/-- The call's exit at either cursor: both leave one empty run. -/
theorem finCall (rd : ByteReader) (j : Nat) (hj : j < 2) : OwnDelFinish A tid j (τ₈ rd) (τ₉ rd) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The one trace from the cut after the call's start. -/
def trThree (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, single 0x80, fun _ => 0, τ₆ rd⟩,
    ⟨false, fun _ => 0, fun _ => 0, τ₇ rd⟩, ⟨false, fun _ => 0, fun _ => 0, τ₈ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, τ₉ rd⟩]

/-- The spine with the outer finish read as the erase of run `0`. -/
def spErase0 : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .push 1, .env (.touch 0) 1, .env (.erase 0) 0, .finish 0]

/-- The spine with the outer finish read as the erase of run `2`. -/
def spErase2 : List DelEdge :=
  [.loop 0 (.free 0 tid 0x40), .env .push 1, .env (.touch 0) 1, .env (.erase 2) 1, .finish 1]

theorem rf (s s₁ : RunState) (hp : s.g.pend = []) (hp' : s₁.g.pend = []) (hm : s.g.marks = [])
    (hm' : s₁.g.marks = []) (hr : ∀ r ∈ s.g.dels, r.rel = none) (hr' : ∀ r ∈ s₁.g.dels, r.rel = none) :
    RelFrame tid s s₁ :=
  relFrame hp hp' hm hm' hr hr'

/-- **The walk with the erase of run `0`.** -/
theorem walk0 (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trThree rd) spErase0 :=
  .loop (freeY rd hV) <|
  .env ⟨_, envStartZ₅ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e])) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeZ₆ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e])) ⟨by simp [τ₆], e, rfl⟩ rfl <|
  .env ⟨_, envFinOuter (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e])) ⟨rfl, rfl⟩ rfl <|
  .finish (finCall rd 0 (by decide))

/-- **The walk with the erase of run `2`.** -/
theorem walk2 (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trThree rd) spErase2 :=
  .loop (freeY rd hV) <|
  .env ⟨_, envStartZ₅ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [τ₆, e])) ⟨_, rfl⟩ rfl <|
  .env ⟨_, envFreeZ₆ (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₆, e]) (by simp [τ₇, e])) ⟨by simp [τ₆], e, rfl⟩ rfl <|
  .env ⟨_, envFinOuter (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [τ₇, e]) (by simp [τ₈, e])) ⟨rfl, rfl⟩ rfl <|
  .finish (finCall rd 1 (by decide))

/-- **The two spines differ before erasure**: the edit and the cursor of
the outer finish, and the exit's index. -/
theorem spines_differ : spErase0 ≠ spErase2 := by decide

/-- **And agree once erased.** -/
theorem spines_erase_eq : spErase0.map DelEdge.erase = spErase2.map DelEdge.erase := by decide

/-- **Their accounts agree at every cut** (`DelWalk.account_erase`). -/
theorem account_three (rd : ByteReader) (hV : V₀.WF A rd) (k : Nat) :
    AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase0.map DelEdge.erase) k ↔
      AccountAt (σ₄ rd) (trThree rd) 0x40 (spErase2.map DelEdge.erase) k :=
  DelWalk.account_erase (walk0 (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV)
    (walk2 rd hV) rfl rfl k

/-- The erased-spine corollary at the walk level: both walks end at the
exit, with equal erased spines (`DelWalk.erase_eq`), from cursors holding
the start's run. -/
theorem erase_three (rd : ByteReader) (hV : V₀.WF A rd) :
    true = true ∧ spErase0.map DelEdge.erase = spErase2.map DelEdge.erase :=
  DelWalk.erase_eq (walk0 (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV)
    (walk2 rd hV) (r := ⟨some (0x40, 0), [], none⟩) rfl rfl

end Three

/-! ## A free, then a reuse of the address -/

section Reuse

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- An allocator step of the other threads, with nothing in flight: what it
changes, or produces a reference to, was absent before it or is one the
other threads reach, and an object it adds holds no references. -/
theorem envTA {c p : Nat → Nat} {s s' : RunState}
    (step : EnvStepX A Ψ Q P (fun _ => 0) c p s.g s'.g)
    (hm : s.g.marks = []) (hm' : s'.g.marks = []) (hp : s.g.pend = []) (hp' : s'.g.pend = [])
    (hL : s.g.L = []) (hL' : s'.g.L = []) (hmine : s'.mine = s.mine) (hz : ∀ q, s.mine q = 0)
    (hc : ∀ q, c q ≤ s.g.held q) (htok : ∀ b, ¬ s.mineTok b) (htok' : ∀ b, ¬ s.hfTok b)
    (hmt : s'.mineTok = s.mineTok) (hht : s'.hfTok = s.hfTok)
    (hacc : ∀ x, (s.g.Changed s'.g x ∨ 0 < p x) →
      s.g.V.heap x = none ∨ OtherAccessible (fun _ => 0) s x)
    (hgrow : ∀ x o', s'.g.V.heap x = some o' →
      s.g.V.heap x = some o' ∨ (s.g.V.heap x = none ∧ o'.2.refs = []))
    (hcw : s'.callWin = s.callWin := by rfl) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) c p s s' where
  step := step
  notCall q := by
    rw [GState.markHeld_nil hm', hz]; have := hc q; omega
  notPending q := by
    rw [GState.markHeld_nil hm', hz, hL]
    have := hc q; simp only [List.count_nil, GState.pendHeld, hp', List.map_nil, List.sum_nil]; omega
  mine_eq := hmine
  access x hx := (hacc x hx).imp_right .inl
  stores x o' y hx hlt := by
    rcases hgrow x o' hx with h | ⟨-, hr⟩
    · rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · rw [hr] at hlt; simp at hlt
  notHeld x _ _ _ _ := by rw [hz]
  visibleGain x o o' y ho ho' hlt _ _ := by
    rcases hgrow x o' ho' with h | ⟨h, -⟩
    · rw [h] at ho; cases ho; exact absurd hlt (Nat.lt_irrefl _)
    · rw [h] at ho; cases ho
  mineTok_eq := hmt
  hfTok_eq := hht
  tokens b h := by rcases h with h | h; exact absurd h (htok b); exact absurd h (htok' b)
  staleRule _ _ _ _ hne := absurd (by rw [hL, hL']) hne
  reserved _ h := absurd h (GState.not_reserved_nil hm _)
  newReserved _ h := absurd h (GState.not_reserved_nil hm' _)
  writerFrame _ h _ := by simp [GState.writers, hp] at h
  callMarks := by rw [hm, hm']
  pend_eq := .inl (by rw [hp, hp'])
  pendFrame := GState.PendKept.of_nil hp
  callChecks _ := by rw [hp, hp']
  callWriters _ _ := by rw [hp, hp']
  checkAccess _ _ h := by rw [hp, hp'] at h; exact absurd h (Nat.lt_irrefl _)
  callWin := hcw
  callWinRec _ _ _ _ := by rw [hp, hp']
  noCallLoan _ _ := by rw [hp, hp']

/-- The fresh box adopted at `0x40`. -/
abbrev Y' : Obj := LeanObjectModelTests.RelySteps.box 1

/-- The view after another thread's allocation of the block at `0x40`,
`Y`'s freed address. -/
def W₁ : AllocView := { V₂ with pending := (0x40, 16) :: V₂.pending }

/-- The view after its adoption of the block as a fresh box `Y'`. -/
def W₂ : AllocView := W₁.publish 0x40 Y'

/-- The threads' references after the adoption: `Y'`'s one. -/
def held₅ : Nat → Nat := fun q => held₄ q + single 0x40 q - Y'.2.refs.count q

/-- After the allocation: the block's token the other thread's. -/
def ρ₁ (rd : ByteReader) : RunState :=
  ⟨⟨W₁, setRcBytes rd 0, held₄, [], [], [e, e], [(0x40, 16)], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the adoption: `Y'` at `0x40`. -/
def ρ₂ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, setRcBytes rd 0, held₅, [], [], [e, e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

/-- After the call's exit at its run `0`. -/
def ρ₃ (rd : ByteReader) : RunState :=
  ⟨⟨W₂, setRcBytes rd 0, held₅, [], [], [e], [], [], [], []⟩, mine₁,
    fun _ => False, fun _ => False, none⟩

theorem apart₂ : V₂.Apart 0x40 16 := by
  refine ⟨fun a o h => ?_, by decide, by decide⟩
  rw [heap₂] at h
  have := LeanObjectModelTests.GlobalInv.mem_of_lookup h
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> left <;> decide

/-- **Another thread allocates the block at `0x40`** (`AllocStep.alloc`). -/
theorem allocR (rd : ByteReader) : AllocStep A (fun _ => 0) (fun _ => 0) (σ₅ rd).g (ρ₁ rd).g :=
  .alloc (p := 0x40) (n := 16) (by decide) (by decide) apart₂ rfl (fun _ _ => rfl) rfl rfl rfl rfl
    rfl rfl (show 0x40 < 2 ^ 48 by decide) (by decide)

/-- **And adopts it as `Y'`** (`AllocStep.adopt`). -/
theorem adoptR (rd : ByteReader) (hV : V₀.WF A rd) :
    AllocStep A (fun q => Y'.2.refs.count q) (single 0x40) (ρ₁ rd).g (ρ₂ rd).g :=
  .adopt (p := 0x40) (o := Y') (show (0x40, Y'.extent) ∈ [(0x40, 16)] by decide)
    (show (0x40, Y'.extent) ∈ W₁.pending by decide) rfl
    (hV.1.objAt (show V₀.heap 0x80 = some Y' from rfl)).2.1 rfl
    (fun q => by simp [Y', LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields]) rfl rfl
    rfl rfl rfl rfl (show ([] : List (Nat × Nat)) = [(0x40, 16)].erase (0x40, Y'.extent) by decide) rfl
    trivial

/-- The allocation, an `OtherStepT` step: no object changes. -/
theorem envAlloc (rd : ByteReader) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun _ => 0) (fun _ => 0) (σ₅ rd) (ρ₁ rd) :=
  envTA (.alloc (allocR rd) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero (fun _ => Nat.zero_le _)
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      rcases h with (h | ⟨o, -, hb⟩) | h
      · exact absurd rfl h
      · exact absurd (fun _ _ _ => rfl) hb
      · exact absurd h (Nat.lt_irrefl 0))
    fun _ _ h => .inl h

/-- The adoption, an `OtherStepT` step: it adds `Y'` at the address `Y`
left, and produces its reference. -/
theorem envAdopt (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (fun q => Y'.2.refs.count q) (single 0x40) (ρ₁ rd) (ρ₂ rd) :=
  envTA (.alloc (adoptR rd hV) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero
    (fun q => by simp [Y', LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields])
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      refine .inl ?_
      by_cases hx : x = 0x40
      · subst hx; rfl
      · exfalso
        rcases h with (h | ⟨o, -, hb⟩) | h
        · exact h (by simp [ρ₁, ρ₂, W₂, AllocView.publish, hx])
        · exact hb fun _ _ _ => rfl
        · simp [single, hx] at h)
    fun x o' h => by
      by_cases hx : x = 0x40
      · subst hx
        refine .inr ⟨rfl, ?_⟩
        have : o' = Y' := by simpa [ρ₂, W₂, AllocView.publish] using h.symm
        subst this; decide
      · exact .inl (by simpa [ρ₁, ρ₂, W₂, AllocView.publish, hx] using h)

/-- The call's exit at its run `0`. -/
theorem finR (rd : ByteReader) : OwnDelFinish A tid 0 (ρ₂ rd) (ρ₃ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace from the cut after the call's start: its free of `Y`, the
other thread's allocation and adoption at `0x40`, the call's exit. -/
def trR (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, fun _ => 0, fun _ => 0, ρ₁ rd⟩,
    ⟨false, fun q => Y'.2.refs.count q, single 0x40, ρ₂ rd⟩, ⟨true, fun _ => 0, fun _ => 0, ρ₃ rd⟩]

/-- Its spine: the allocator steps leave the list. -/
def spR : List DelEdge := [.loop 0 (.free 0 tid 0x40), .env .keep 0, .env .keep 0, .finish 0]

/-- **The walk.** -/
theorem walkR (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trR rd) spR :=
  .loop (freeY rd hV) <|
  .env ⟨_, envAlloc (cw := fun _ => False) rd⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [ρ₁, e])) rfl rfl <|
  .env ⟨_, envAdopt (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [ρ₁, e]) (by simp [ρ₂, e])) rfl rfl <|
  .finish (finR rd)

/-- **The address is reused**: absent after the call's free of `Y`, and
present again, as `Y'`, in the final heap. -/
theorem address_reused (rd : ByteReader) :
    (cutAt (σ₄ rd) (trR rd) 1).g.V.heap 0x40 = none ∧
      (cutAt (σ₄ rd) (trR rd) (trR rd).length).g.V.heap 0x40 = some Y' :=
  ⟨rfl, rfl⟩

/-- **The address-based statement fails**: "no address the call frees is
in the final heap" is false at `0x40`. -/
theorem address_statement_fails (rd : ByteReader) :
    ¬ ∀ m j i₁ t a' : Nat, spR[m]? = some (DelEdge.loop j (.free i₁ t a')) →
      (cutAt (σ₄ rd) (trR rd) (trR rd).length).g.V.heap a' = none := fun h => by
  have := h 0 0 0 tid 0x40 rfl
  rw [(address_reused rd).2] at this; cases this

/-- **The lifetime statement holds** (`DelWalk.free_lifetimes_ne`): no
lifetime the call frees is live at the final cut. -/
theorem lifetime_statement (rd : ByteReader) (hV : V₀.WF A rd) :
    ∀ m j i₁ t a' : Nat, spR[m]? = some (DelEdge.loop j (.free i₁ t a')) → ∀ b b',
      liveAt (σ₄ rd) (trR rd) a' m = some b →
      liveAt (σ₄ rd) (trR rd) a' (trR rd).length = some b' → b ≠ b' := by
  intro m j i₁ t a' hm b b' hb hb'
  have hlt : m < (trR rd).length := by
    have := (List.getElem?_eq_some_iff.mp hm).1; simpa [spR, trR] using this
  exact (walkR (Ψ := []) (Q := fun _ => True) (P := fun _ => True) rd hV).free_lifetimes_ne hlt hm
    hb hb'

/-- **Two lifetimes at one address**: `Y`'s, present from the trace's
first cut, the one the call's free is charged to, and `Y'`'s, born at
cut `3`. -/
theorem lifetimes_two (rd : ByteReader) :
    lifetimeAt (σ₄ rd) (trR rd) 0x40 0 = some ⟨0x40, 0⟩ ∧
      lifetimeAt (σ₄ rd) (trR rd) 0x40 3 = some ⟨0x40, 3⟩ ∧
      lifetimeAt (σ₄ rd) (trR rd) 0x40 4 = some ⟨0x40, 3⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- **Nothing the call frees is charged to `Y'`**: the one free on the
spine is charged to `Y`'s lifetime `⟨0x40, 0⟩`. -/
theorem free_charged (rd : ByteReader) :
    ∀ m j i₁ t a' : Nat, spR[m]? = some (DelEdge.loop j (.free i₁ t a')) →
      lifetimeAt (σ₄ rd) (trR rd) a' m = some ⟨0x40, 0⟩ := by
  intro m j i₁ t a' hm
  rcases m with _ | _ | _ | _ | m <;> simp [spR] at hm
  obtain ⟨-, -, -, rfl⟩ := hm; rfl

/-- At the reuse: `Y'`'s lifetime is not `Y`'s, though the address is. -/
theorem reuse_ne (rd : ByteReader) :
    lifetimeAt (σ₄ rd) (trR rd) 0x40 0 ≠ lifetimeAt (σ₄ rd) (trR rd) 0x40 3 := by
  rw [(lifetimes_two rd).1, (lifetimes_two rd).2.1]; decide

end Reuse

/-! ## A retirement is a death -/

section Retire

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {cw : Nat → Prop}

/-- `Z`, at `0x80`. -/
abbrev bZ : Obj := LeanObjectModelTests.RelySteps.box 1

/-- The threads' references after `Z`'s retirement. -/
def held₆ : Nat → Nat := fun q => held₄ q + bZ.2.refs.count q - single 0x80 q

/-- After another thread's retirement of `Z` (`AllocStep.retire`): its
block back to the thread's raw tokens. -/
def κ₁ (rd : ByteReader) : RunState :=
  ⟨⟨V₂.retire 0x80 bZ.extent, setRcBytes rd 0, held₆, [], [], [e, e], [(0x80, bZ.extent)], [], [], []⟩,
    mine₁, fun _ => False, fun _ => False, none⟩

/-- After the call's exit at its run `0`. -/
def κ₂ (rd : ByteReader) : RunState :=
  ⟨⟨V₂.retire 0x80 bZ.extent, setRcBytes rd 0, held₆, [], [], [e], [(0x80, bZ.extent)], [], [], []⟩,
    mine₁, fun _ => False, fun _ => False, none⟩

/-- **Another thread retires `Z`** (`AllocStep.retire`). -/
theorem retireZ (rd : ByteReader) (hV : V₀.WF A rd) :
    AllocStep A (single 0x80) (fun q => bZ.2.refs.count q) (σ₅ rd).g (κ₁ rd).g :=
  .retire (p := 0x80) (o := bZ) rfl rfl (by show 1 ≤ held₄ 0x80; rw [held₄Z]; exact Nat.le_refl 1)
    (show (0x80, bZ.extent) ∈ V₂.blocks by decide) (StaleOnly.nil _) (fun _ h => by cases h) rfl rfl
    rfl rfl rfl rfl rfl rfl ((wf₂ hV).1.objAt rfl)

/-- The retirement, an `OtherStepT` step: it changes `Z` alone, which the
other thread holds. -/
theorem envRetire (rd : ByteReader) (hV : V₀.WF A rd) :
    OtherStepT A Ψ Q P tid cw (fun _ => 0) (single 0x80) (fun q => bZ.2.refs.count q) (σ₅ rd) (κ₁ rd) :=
  envTA (.alloc (retireZ rd hV) rfl rfl) rfl rfl rfl rfl rfl rfl rfl mine₁_zero single_le_held₄
    (fun _ h => h) (fun _ h => h) rfl rfl
    (fun x h => by
      by_cases hx : x = 0x80
      · subst hx
        refine .inr (.root (.inl ?_))
        show mine₁ 0x80 + 0 + GState.parkedHeld _ 0x80 + 0 < held₄ 0x80
        simp [σ₅, mine₁_zero, GState.parkedHeld, GState.markHeld, GState.pendHeld, held₄Z]
      · exfalso
        rcases h with (h | ⟨o, -, hb⟩) | h
        · exact h (by simp [σ₅, κ₁, AllocView.retire, LeanHeap.erase, hx])
        · exact hb fun _ _ _ => rfl
        · simp [bZ, LeanObjectModelTests.RelySteps.box, ObjBody.refs, ObjBody.fields] at h)
    fun x o' h => .inl (by
      by_cases hx : x = 0x80
      · subst hx; simp [κ₁, AllocView.retire, LeanHeap.erase] at h
      · simpa [σ₅, κ₁, AllocView.retire, LeanHeap.erase, hx] using h)

/-- The call's exit at its run `0`. -/
theorem finK (rd : ByteReader) : OwnDelFinish A tid 0 (κ₁ rd) (κ₂ rd) :=
  .finish (.finish rfl rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The trace from the cut after the call's start: its free of `Y`, the
other thread's retirement of `Z`, the call's exit. -/
def trK (rd : ByteReader) : List RunStep :=
  [⟨true, fun _ => 0, fun _ => 0, σ₅ rd⟩, ⟨false, single 0x80, fun q => bZ.2.refs.count q, κ₁ rd⟩,
    ⟨true, fun _ => 0, fun _ => 0, κ₂ rd⟩]

/-- **The walk.** -/
theorem walkK (rd : ByteReader) (hV : V₀.WF A rd) :
    DelWalk A Ψ Q P tid (fun _ => 0) true 0 (σ₄ rd) (trK rd)
      [.loop 0 (.free 0 tid 0x40), .env .keep 0, .finish 0] :=
  .loop (freeY rd hV) <|
  .env ⟨_, envRetire (cw := fun _ => False) rd hV⟩
    (rf _ _ rfl rfl rfl rfl (by simp [σ₅, e]) (by simp [κ₁, e])) rfl rfl <|
  .finish (finK rd)

/-- **The retirement ends `Z`'s lifetime**: present, with the lifetime
`⟨0x80, 0⟩`, until the retirement, after which `liveAt` is `none`. -/
theorem retire_death (rd : ByteReader) :
    lifetimeAt (σ₄ rd) (trK rd) 0x80 1 = some ⟨0x80, 0⟩ ∧ liveAt (σ₄ rd) (trK rd) 0x80 2 = none ∧
      liveAt (σ₄ rd) (trK rd) 0x80 3 = none :=
  ⟨rfl, rfl, rfl⟩

end Retire

end LeanObjectModelTests.DelAccount
