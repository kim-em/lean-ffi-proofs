/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.GetWindow
import LeanObjectModelTests.ArrayGlobal

/-!
# A shared protected object read after another thread's step (IRUN-BUILD-1)

The caller's frame holds one reference to the multi-threaded box `w`
(`0x40`, protected: `Q = Q₀ = {w}`), and the persistent ref `x` (`0x100`,
a global the call reads, `G`) holds the other: `w` at count `-2`
(`g₀`, a state of the discipline, `disc₀`). Another thread's
`lean_st_ref_get` on `x` runs as three of its steps, each another
thread's step in the discipline (`otherOpen`, `otherInc`, `otherClose`):
it opens the window (`x`'s slot null, the word's reference the getter's),
increments `w` (`-3`), and closes it (the word back in `x`'s slot, the
getter keeping its reference).

The call starts with the window incremented (`g₂`): it reads `x` alone,
its slot null. After the close it reads `w` through `x`, at `-3`. Its
run is the close, an other threads' event, then its own `lean_inc_ref`
of `w`, a retain of an object of `Q` the lift's domain admits
(`LiftStepOK`: `rc ≤ 0`):
- `not_restarts`: no restart from `g₂` is at `IRestartsP` (`LiftAt`'s
  `protect` asks count 0 of what the call reads in `Q₀`);
- `restartsLe`: from `g₂` the run is at `IRestartsRLe` at the rely step
  keeping allocator backing (`OtherStepB`, which each step of the get is:
  `pbOpen`, `pbInc`, `pbClose`; `IRun.iRestartsRLe_ownEnv`), and `lifts`
  lifts it (`IRun.iLiftsRLe_ownEnv`), the shared object of `Q₀` read at `-3`.
-/

namespace LeanObjectModelTests.IRunBuild

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RelySteps (box)
open LeanObjectModelTests.GetWindow (gPHdr gbP g0P)
open LeanObjectModelTests.ArrayGlobal (countApart_ofList countWordAt_ofList)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The world -/

/-- Both objects allocator-backed. -/
def blk : List (Nat × Nat) := [(0x40, 16), (0x100, 16)]

def VK (l : List (Nat × Obj)) : AllocView := ⟨.ofList l, [], blk⟩

/-- Before the get: `x` holding `w`, `w` at `-2`. -/
def l₀ : List (Nat × Obj) := [(0x40, box (-2)), (0x100, gbP)]
/-- The window open: `x`'s slot null. -/
def l₁ : List (Nat × Obj) := [(0x40, box (-2)), (0x100, g0P)]
/-- The window's increment: `w` at `-3`. -/
def l₂ : List (Nat × Obj) := [(0x40, box (-3)), (0x100, g0P)]
/-- The close: `w` back in `x`'s slot. -/
def l₃ : List (Nat × Obj) := [(0x40, box (-3)), (0x100, gbP)]

/-- The caller's frame: one reference to `w`. -/
def hfK : Nat → Nat := heldOf [(0x40, 1)]

/-- The protected objects: `w`. -/
def QK : Nat → Prop := (· = 0x40)

/-- The call's global: `x`. -/
def GK : Nat → Prop := (· = 0x100)

def g₀ : GState := ⟨VK l₀, readerOf l₀, heldOf [(0x40, 1)], [], [], [], [], [], [], []⟩

def g₁ : GState :=
  { g₀ with V := VK l₁, rd := readerOf l₁, held := heldOf [(0x40, 2)],
            pend := [.refGet 0x100 0x40 .open (.persistent [])] }

def g₂ : GState :=
  { g₁ with V := VK l₂, rd := readerOf l₂, held := heldOf [(0x40, 3)],
            L := [] ++ List.replicate (incSkipped (-2) 1) (.skippedInc 0x40),
            pend := [.refGet 0x100 0x40 .incd (.persistent [])] }

def g₃ : GState :=
  { g₂ with V := VK l₃, rd := readerOf l₃, held := heldOf [(0x40, 2)], pend := [] }

def σ₀ : RunState := ⟨g₀, fun _ => 0, fun _ => False, fun _ => False, none⟩
def σ₁ : RunState := ⟨g₁, fun _ => 0, fun _ => False, fun _ => False, none⟩
def σ₂ : RunState := ⟨g₂, fun _ => 0, fun _ => False, fun _ => False, none⟩
def σ₃ : RunState := ⟨g₃, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem heap_cases {a b : Obj} {x : Nat} {o : Obj}
    (h : LeanHeap.ofList [(0x40, a), (0x100, b)] x = some o) :
    (x = 0x40 ∧ o = a) ∨ (x = 0x100 ∧ o = b) := by
  simp only [LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

theorem wfK {a b : Obj} (hok : HeapListOK A [(0x40, a), (0x100, b)]) (ha : a.extent ≤ 16)
    (hb : b.extent ≤ 16) : (VK [(0x40, a), (0x100, b)]).WF A (readerOf [(0x40, a), (0x100, b)]) := by
  refine ⟨encodes_readerOf (by simp) hok, List.nodup_nil, (fun _ h => nomatch h), by simp [VK, blk],
    fun bl hbl => ?_, hok.readerOf_within⟩
  simp only [VK, blk, List.mem_cons, List.not_mem_nil, or_false] at hbl
  rcases hbl with rfl | rfl
  · refine ⟨⟨a, rfl, ha⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases heap_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact .inl (by decide)
  · refine ⟨⟨b, rfl, hb⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases heap_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (by omega)
    · exact absurd rfl hne

theorem wf₀ : (VK l₀).WF A (readerOf l₀) := wfK (a := box (-2)) (b := gbP) (by decide) (by decide) (by decide)
theorem wf₁ : (VK l₁).WF A (readerOf l₁) := wfK (a := box (-2)) (b := g0P) (by decide) (by decide) (by decide)
theorem wf₂ : (VK l₂).WF A (readerOf l₂) := wfK (a := box (-3)) (b := g0P) (by decide) (by decide) (by decide)
theorem wf₃ : (VK l₃).WF A (readerOf l₃) := wfK (a := box (-3)) (b := gbP) (by decide) (by decide) (by decide)

theorem laid₀ : σ₀.Laid A hfK := RunState.Laid.of_laid wf₀.laid
theorem laid₁ : σ₁.Laid A hfK := RunState.Laid.of_laid wf₁.laid
theorem laid₂ : σ₂.Laid A hfK := RunState.Laid.of_laid wf₂.laid
theorem laid₃ : σ₃.Laid A hfK := RunState.Laid.of_laid wf₃.laid

theorem toks (g : GState) (hp : g.V.pending = []) (hr : g.raw = []) (hs : g.resv = []) : g.TokensOK := by
  refine ⟨by rw [hr, hs]; exact List.nodup_nil, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rw [hr, hs] at hb; cases hb
  · rw [hs] at hb; cases hb
  · rw [hp] at hb; cases hb

theorem VK₁_eq : VK l₁ = { VK l₀ with heap := (VK l₀).heap.set 0x100 g0P } := by
  simp only [VK]
  congr 1
  funext x
  by_cases e : x = 0x100
  · subst e; rfl
  · by_cases e1 : x = 0x40
    · subst e1; rfl
    · simp [l₀, l₁, LeanHeap.set, LeanHeap.ofList, List.lookup, e, beq_false_of_ne e,
        beq_false_of_ne e1]

theorem VK₂_eq : VK l₂ = { VK l₁ with heap := (VK l₁).heap.setRc 0x40 (incRefN (box (-2)).1.rc 1) } := by
  simp only [VK]
  congr 1
  funext x
  by_cases e : x = 0x40
  · subst e; first | rfl | decide
  · by_cases e1 : x = 0x100
    · subst e1; rfl
    · simp [l₁, l₂, LeanHeap.setRc, LeanHeap.ofList, List.lookup, e, beq_false_of_ne e,
        beq_false_of_ne e1]

theorem VK₃_eq : VK l₃ = { VK l₂ with heap := (VK l₂).heap.set 0x100 gbP } := by
  simp only [VK]
  congr 1
  funext x
  by_cases e : x = 0x100
  · subst e; rfl
  · by_cases e1 : x = 0x40
    · subst e1; rfl
    · simp [l₂, l₃, LeanHeap.set, LeanHeap.ofList, List.lookup, e, beq_false_of_ne e,
        beq_false_of_ne e1]

/-! ## The bytes each step writes -/

theorem writes₀₁ : WritesOnly (readerOf l₀) (readerOf l₁) 0x100 (Obj.extent gbP) := fun x hx => by
  have e0 : (box (-2)).encode.length = 16 := by decide
  have e1 : gbP.encode.length = 16 := by decide
  have e2 : g0P.encode.length = 16 := by decide
  have e3 : gbP.extent = 16 := by decide
  show readerOf l₁ x = readerOf l₀ x
  rw [e3] at hx
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₀, l₁, List.find?, h]
  · have h0 : ¬ x < 64 + 16 := by omega
    have h1 : ¬ x < 256 + 16 := by omega
    simp [readerOf, l₀, l₁, List.find?, e0, e1, e2, h0, h1]

theorem writes₁₂ : WritesOnly (readerOf l₁) (readerOf l₂) 0x40 4 := fun x hx => by
  have e1 : (box (-2)).encode.length = 16 := by decide
  have e2 : (box (-3)).encode.length = 16 := by decide
  have e3 : g0P.encode.length = 16 := by decide
  show readerOf l₂ x = readerOf l₁ x
  rcases hx with hx | hx
  · have h : ¬ 64 ≤ x := by omega
    have h' : ¬ 256 ≤ x := by omega
    simp [readerOf, l₁, l₂, List.find?, h, h']
  · by_cases h16 : x < 80
    · have key : ∀ k, k < 16 → 4 ≤ k → (box (-3)).encode[k]? = (box (-2)).encode[k]? := by decide
      have h1 : 64 ≤ x := by omega
      have h2 : x < 64 + 16 := by omega
      simp only [readerOf, l₁, l₂, List.find?, e1, e2, h1, h2, decide_true, and_self]
      exact key (x - 64) (by omega) (by omega)
    · have h1 : ¬ x < 64 + 16 := by omega
      simp [readerOf, l₁, l₂, List.find?, e1, e2, e3, h1]

theorem writes₂₃ : WritesOnly (readerOf l₂) (readerOf l₃) 0x100 (Obj.extent g0P) := fun x hx => by
  have e0 : (box (-3)).encode.length = 16 := by decide
  have e1 : gbP.encode.length = 16 := by decide
  have e2 : g0P.encode.length = 16 := by decide
  have e3 : g0P.extent = 16 := by decide
  show readerOf l₃ x = readerOf l₂ x
  rw [e3] at hx
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₂, l₃, List.find?, h]
  · have h0 : ¬ x < 64 + 16 := by omega
    have h1 : ¬ x < 256 + 16 := by omega
    simp [readerOf, l₂, l₃, List.find?, e0, e1, e2, h0, h1]

/-! ## The get's three steps -/

theorem openK :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) g₀ g₁ := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inr (.inl ⟨rfl, gbP, rfl, rfl⟩), (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) VK₁_eq ?_ rfl rfl rfl rfl rfl rfl rfl
    writes₀₁ (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [g₁, g₀, heldOf, List.lookup, e, beq_false_of_ne e]

theorem incK :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) g₁ g₂ := by
  refine PendStep.getInc (x := 0x100) (w := 0x40) (l := .persistent []) (List.mem_singleton_self _)
    (fun h => absurd h (by decide)) (fun _ => ?_) ?_ rfl rfl rfl rfl rfl ?_
  · refine ⟨box (-2), List.not_mem_nil, rfl, show RcRange (-2) from ⟨by decide, by decide⟩,
      countWordAt_ofList rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
        (by simp) (by decide),
      fun _ _ _ => countApart_ofList (by decide) (by simp) (by decide),
      ⟨box (-2), rfl, VK₂_eq, writes₁₂, by decide⟩, rfl⟩
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [g₂, g₁, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [g₂, g₁]

theorem closeK :
    PendStep A (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (fun _ => 0) g₂ g₃ := by
  refine PendStep.getClose (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    (List.mem_singleton_self _) rfl List.not_mem_nil (by decide)
    (fun _ => ⟨List.not_mem_nil, rfl, by decide⟩) VK₃_eq ?_ rfl rfl rfl rfl rfl rfl ?_ writes₂₃
    (fun _ => wf₃.1.1 0x100 gbP rfl) (by decide)
    (fun _ => ⟨box (-3), rfl, by decide, GState.not_marked_nil rfl _⟩)
  · funext q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [g₃, g₂, heldOf, List.lookup, e, beq_false_of_ne e]
  · simp [g₃, g₂, g₁]

/-! ## The discipline before the get, and each step another thread's -/

theorem disc₀ : Discipline QK hfK σ₀ where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := l₀) (hl := [(0x40, 1)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hfK q ≤ heldOf [(0x40, 1)] q
    simp [hfK]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hfK q ≤ heldOf [(0x40, 1)] q
    simp [hfK]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₀
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σ₀, g₀])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σ₀, g₀]) fun _ _ => by simp [σ₀, g₀]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem incSk : incSkipped (-2) 1 = 0 := by decide

theorem hL₂ : g₂.L = [] := by
  show [] ++ List.replicate (incSkipped (-2) 1) (InFlight.skippedInc 0x40) = []
  rw [show incSkipped (-2) 1 = 0 by decide]; rfl

theorem hL₃ : g₃.L = [] := hL₂

theorem hfK_ne {q : Nat} (e : q ≠ 0x40) : hfK q = 0 := by
  simp [hfK, heldOf, List.lookup, beq_false_of_ne e]

theorem changed₀₁ {x : Nat} (hx : g₀.Changed g₁ x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := g₁) laid₀.1 (a := 0x100) rfl (Nat.le_refl _) writes₀₁ hx
    with h | h
  · refine Classical.byContradiction fun e => h ?_
    show (VK l₁).heap x = (VK l₀).heap x
    rw [VK₁_eq]; simp [LeanHeap.set, e]
  · exact h

theorem changed₁₂ {x : Nat} (hx : g₁.Changed g₂ x) : x = 0x40 := by
  rcases GState.Changed.heap_or_eq (s' := g₂) laid₁.1 (a := 0x40) rfl (by decide) writes₁₂ hx
    with h | h
  · refine Classical.byContradiction fun e => h ?_
    show (VK l₂).heap x = (VK l₁).heap x
    rw [VK₂_eq]; simp [LeanHeap.setRc, e]
  · exact h

theorem changed₂₃ {x : Nat} (hx : g₂.Changed g₃ x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := g₃) laid₂.1 (a := 0x100) rfl (Nat.le_refl _) writes₂₃ hx
    with h | h
  · refine Classical.byContradiction fun e => h ?_
    show (VK l₃).heap x = (VK l₂).heap x
    rw [VK₃_eq]; simp [LeanHeap.set, e]
  · exact h

/-- `x`, persistent, is a root every thread reaches. -/
theorem x_other (σ : RunState) (o : Obj) (ho : σ.g.V.heap 0x100 = some o) (h0 : o.1.rc = 0)
    (hD : 0x100 ∉ σ.g.D) : OtherAccessible hfK σ 0x100 :=
  .root (.inr ⟨⟨o, ho, h0⟩, hD⟩)

/-- **The opening is another thread's step**: it changes the persistent
`x`, and produces the reference to `w` it parks, `w` reached through
`x`'s slot. -/
theorem otherOpen : OtherStep A [] QK hfK (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σ₀ σ₁ := by
  refine ⟨.pending openK (fun x _ _ _ hne hq => by subst hq; exact (hne (by simp [σ₀, σ₁, g₁, g₀])).elim),
    RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₀, g₀, GState.writers]), rfl, .inr (.inl openK),
    fun _ h => absurd h (by simp [σ₀, g₀]), fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [σ₀, σ₁, g₀, g₁]) | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hfK q ≤ heldOf [(0x40, 1)] q
    simp [hfK]
  · rw [GState.markHeld_nil rfl]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [σ₀, σ₁, g₀, g₁, hfK_ne e, GState.pendHeld, GState.winHeld, PendingOp.parked,
        PendingOp.winParked, Lender.parkedAt, e]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changed₀₁ hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (x_other σ₀ gbP rfl rfl List.not_mem_nil))
    · exact .inr (.inl (.edge (x_other σ₀ gbP rfl rfl List.not_mem_nil) rfl (by decide) trivial))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [g0P, ObjBody.refs] at hy
    · have : σ₁.g.V.heap x = σ₀.g.V.heap x := by
        show (VK l₁).heap x = (VK l₀).heap x
        rw [VK₁_eq]; simp [LeanHeap.set, e]
      rw [this] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changed₀₁ hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [g0P, ObjBody.refs] at hlt
    · have : σ₁.g.V.heap x = σ₀.g.V.heap x := by
        show (VK l₁).heap x = (VK l₀).heap x
        rw [VK₁_eq]; simp [LeanHeap.set, e]
      rw [this, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

theorem disc₁ : Discipline QK hfK σ₁ := (otherOpen.discipline disc₀).2.1

/-- The open window reaches its word: it parks the word's reference. -/
theorem win_reach (ph : WinPhase) (g : GState) :
    g.OpReach (.refGet 0x100 0x40 ph (.persistent [])) 0x40 :=
  .root (.inl (by cases ph <;> decide))

/-- **The increment is another thread's step**: it changes `w` alone,
which the window it acts for reaches. -/
theorem otherInc : OtherStep A [] QK hfK (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σ₁ σ₂ := by
  have hop : ∃ op ∈ g₁.pend, g₂.pend.count op ≠ g₁.pend.count op ∧ g₁.OpReach op 0x40 :=
    ⟨_, List.mem_singleton_self _, by decide, win_reach .open g₁⟩
  refine ⟨.pending incK (fun x _ _ _ hne hq => by subst hq; exact (hne (by simp [σ₁, σ₂, g₂, g₁])).elim),
    RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₁, g₁, g₀, GState.writers, PendingOp.writer?]), rfl, .inr (.inl incK),
    fun op hop y hy => ?_, fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [σ₁, σ₂, g₁, g₂]) | _ => simp [PendingOp.callLent] at hl⟩
  · show 0 + 0 + hfK q ≤ heldOf [(0x40, 2)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfK_ne e]
  · rw [GState.markHeld_nil rfl]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [σ₁, σ₂, g₀, g₁, g₂, hfK_ne e, GState.pendHeld, GState.winHeld, PendingOp.parked,
        PendingOp.winParked, Lender.parkedAt, e]
  · have hx' : x = 0x40 := by
      rcases hx with hx | hx
      · exact changed₁₂ hx
      · by_cases e : x = 0x40
        · exact e
        · simp [e] at hx
    subst hx'
    exact .inr (.inr (.inr (.inr (.inr ⟨incK, hop⟩))))
  · by_cases e : x = 0x40
    · subst e; cases hx; simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hy
    · have : σ₂.g.V.heap x = σ₁.g.V.heap x := by
        show (VK l₂).heap x = (VK l₁).heap x
        rw [VK₂_eq]; simp [LeanHeap.setRc, e]
      rw [this] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x40 := changed₁₂ hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x40
    · subst e; cases ho'; simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt
    · have : σ₂.g.V.heap x = σ₁.g.V.heap x := by
        show (VK l₂).heap x = (VK l₁).heap x
        rw [VK₂_eq]; simp [LeanHeap.setRc, e]
      rw [this, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)
  · simp only [σ₁, g₁, List.mem_singleton] at hop; subst hop
    simp [PendingOp.keptAt, σ₂, g₂, g₁, Lender.nodes] at hy

theorem disc₂ : Discipline QK hfK σ₂ := (otherInc.discipline disc₁).2.1

/-- **The close is another thread's step**: it changes the persistent
`x`, storing into its slot the word its window reaches. -/
theorem otherClose : OtherStep A [] QK hfK (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0)
    (fun _ => 0) σ₂ σ₃ := by
  have hop : ∃ op ∈ g₂.pend, g₃.pend.count op ≠ g₂.pend.count op ∧ g₂.OpReach op 0x40 :=
    ⟨_, List.mem_singleton_self _, by decide, win_reach .incd g₂⟩
  refine ⟨.pending closeK (fun x _ _ _ hne hq => by subst hq; exact (hne (by simp [σ₂, σ₃, g₃, g₂, g₁])).elim),
    RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σ₂, g₂, g₁, g₀, GState.writers, PendingOp.writer?]), rfl, .inr (.inl closeK),
    fun op hop y hy => ?_, fun op hl => by cases op with | refGet x y b l => (cases l <;> simp [PendingOp.callLent] at hl; simp [σ₂, σ₃, g₂, g₃]) | _ => simp [PendingOp.callLent] at hl⟩
  · show (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) + 0 + hfK q ≤ heldOf [(0x40, 3)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfK_ne e, e]
  · rw [GState.markHeld_nil rfl]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [σ₂, σ₃, g₀, g₁, g₂, g₃, incSk, hfK_ne e, GState.pendHeld, GState.winHeld, PendingOp.parked,
        PendingOp.winParked, Lender.parkedAt, e]
  · have hx' : x = 0x100 := by
      rcases hx with hx | hx
      · exact changed₂₃ hx
      · exact absurd hx (by decide)
    subst hx'
    exact .inr (.inl (x_other σ₂ g0P rfl rfl List.not_mem_nil))
  · by_cases e : x = 0x100
    · subst e
      have h3 : σ₃.g.V.heap 0x100 = some gbP := rfl
      have h2 : σ₂.g.V.heap 0x100 = some g0P := rfl
      rw [h3] at hx; cases hx; rw [h2] at hy
      have hy' : y = 0x40 := by
        by_cases ey : y = 0x40
        · exact ey
        · simp [gbP, g0P, ObjBody.refs, IsScalar, Ne.symm ey] at hy
      subst hy'
      exact .inr (.inr ⟨closeK, hop⟩)
    · have : σ₃.g.V.heap x = σ₂.g.V.heap x := by
        show (VK l₃).heap x = (VK l₂).heap x
        rw [VK₃_eq]; simp [LeanHeap.set, e]
      rw [this] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changed₂₃ hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · have : σ₃.g.V.heap x = σ₂.g.V.heap x := by
        show (VK l₃).heap x = (VK l₂).heap x
        rw [VK₃_eq]; simp [LeanHeap.set, e]
      rw [this, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)
  · simp only [σ₂, g₂, List.mem_singleton] at hop; subst hop
    simp [PendingOp.keptAt, σ₃, g₃, g₂, Lender.nodes] at hy

theorem disc₃ : Discipline QK hfK σ₃ := (otherClose.discipline disc₂).2.1

/-! ## The call's run: the close, then its retain of `w` -/

/-- The call at `g₂`: holding nothing, reading `x` through its global. -/
def sK : CallState := ⟨VK l₂, readerOf l₂, fun _ => 0, [], []⟩

/-- After the close. -/
def sK₃ : CallState := sK.withView (VK l₃) (readerOf l₃)

/-- After the call's `lean_inc_ref(w)`. -/
def tK : CallState :=
  ⟨{ VK l₃ with heap := (VK l₃).heap.setRc 0x40 (incRefN (box (-3)).1.rc 1) },
    writeBytes (readerOf l₃) 0x40 (rcBytes (incRefN (box (-3)).1.rc 1)),
    fun q => sK₃.held q + if q = 0x40 then 1 else 0, [], []⟩

/-- The run's events: the other threads' close, then the retain. -/
def evsK : List CallEvent := [.env (VK l₃) (readerOf l₃), .own tK]

/-- After the close the call reads `w` through `x`. -/
theorem reads₃ : sK₃.Reads GK 0x40 :=
  .edge (.root (.inr rfl)) rfl (by decide)

theorem incK₃ : IncRefN 0x40 1 sK₃.view sK₃.bytes (.ok (tK.view, tK.bytes)) :=
  ⟨box (-3), rfl, rfl,
    fun x hx => writeBytes_writesOnly (readerOf l₃) 0x40 _ x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem runK (E : RuntimeEnv A) : IRun E GK sK evsK tK :=
  .env (.own (.retain reads₃ (by decide) incK₃) (.nil _))

theorem at₂ : σ₂.At sK :=
  ⟨rfl, rfl, rfl, (fun b => by simp [σ₂, sK]), (fun _ h => by cases h), (fun _ h => by cases h),
    List.nodup_nil⟩

theorem at₃ : σ₃.At sK₃ :=
  ⟨rfl, rfl, rfl, (fun b => by simp [σ₃, sK₃, sK, CallState.withView]),
    (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩

/-- **No restart from `g₂` is at `IRestartsP`**: after the close, a step
of another thread's from a state of the discipline, the call reads `w`,
of `Q₀`, at `-3`, where `LiftAt` asks count 0. -/
theorem not_restarts (Fin : RunState → CallState → Prop) :
    ¬ IRestarts A [] QK QK hfK GK Fin σ₂ sK evsK := fun h => by
  have hL := (h _ _ σ₃ otherClose rfl rfl disc₃ laid₃ (toks _ rfl rfl rfl) at₃).1 tK [] rfl
  exact absurd (hL.protect 0x40 reads₃ rfl (box (-3)) rfl) (by decide)

/-- At `g₂` every object is allocator-backed. -/
theorem backed₂ : sK.view.Backed := fun c o ho _ => by
  rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨16, by decide⟩
  · exact ⟨16, by decide⟩

/-- What a restart carries at `g₂`: `x` persistent, `w` at `-2`, every
count in range. -/
theorem restartOK₂ : RestartOK QK hfK GK σ₂ sK where
  roots _ hg := by subst hg; exact .inr ⟨⟨g0P, rfl, rfl⟩, List.not_mem_nil⟩
  protect c _ hq o ho := by
    subst hq; cases ho; decide
  ranges c o ho := by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩
  backed := backed₂

theorem hevK : ∀ e ∈ evsK, (∃ t, e = .own t) ∨ ∃ V rd, e = .env V rd := by
  intro e he
  simp only [evsK, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- Each step of this file's worlds keeps the allocator records, each
object its extent and kind. -/
theorem keptK {g g' : GState} (hb : g'.V.blocks = g.V.blocks)
    (he : ∀ x o o', g.V.heap x = some o → g'.V.heap x = some o' →
      o'.extent = o.extent ∧ o'.2.someBlock = o.2.someBlock) : g.BackingKept g' :=
  GState.BackingKept.of_blocks_extent hb he

/-- The get's steps keep allocator backing (`OtherStepB`): the boxes and
refs keep their extents and kinds. -/
theorem pbOpen : OtherStepB A [] QK hfK (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σ₀ σ₁ :=
  ⟨otherOpen, keptK rfl fun x o o' ho ho' => by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ho' <;> decide⟩

theorem pbInc : OtherStepB A [] QK hfK (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σ₁ σ₂ :=
  ⟨otherInc, keptK rfl fun x o o' ho ho' => by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ho' <;> decide⟩

theorem pbClose : OtherStepB A [] QK hfK (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0)
    (fun _ => 0) σ₂ σ₃ :=
  ⟨otherClose, keptK rfl fun x o o' ho ho' => by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ho' <;> decide⟩

/-- The rely step keeping allocator backing gives what the restarts ask
of it: an `OtherStepP` step, `HeapBacked` kept. -/
theorem hRB : ∀ c p σ σ', OtherStepB A [] QK hfK c p σ σ' →
    OtherStep A [] QK hfK c p σ σ' ∧ (HeapBacked σ → HeapBacked σ') :=
  fun _ _ _ _ h => ⟨OtherStepPB.toOtherStepP h, OtherStepPB.heapBacked h⟩

/-- **From `g₂` the run is at `IRestartsRLe`** at the rely step keeping
allocator backing (`IRun.iRestartsRLe_ownEnv`): the shared `w` the call
reads after the close at `-3`, at most 0. -/
theorem restartsLe (E : RuntimeEnv A) :
    IRestartsRLe A [] QK QK (fun _ => False) hfK (OtherStepB A [] QK hfK) GK (fun _ _ => True) σ₂ sK
      evsK :=
  IRun.iRestartsRLe_ownEnv hRB (fun _ h => h) (by decide) (runK E) hevK (fun _ _ _ _ _ _ _ => trivial)
    at₂ disc₂ laid₂ (toks _ rfl rfl rfl) restartOK₂

/-- **The run lifts** (`IRun.iLiftsRLe_ownEnv`), its restart not at
`IRestartsP` (`not_restarts`). -/
theorem lifts (E : RuntimeEnv A) :
    ILiftsR A [] QK QK (fun _ => False) hfK (OtherStepB A [] QK hfK) GK (fun _ _ => True) σ₂ sK evsK :=
  IRun.iLiftsRLe_ownEnv_all hRB (fun _ h => h) (by decide) (runK E) hevK (fun _ _ _ _ _ => trivial)
    at₂ disc₂ laid₂ (toks _ rfl rfl rfl) restartOK₂ (fun _ => GState.callIdle_nil rfl)

/-! ## Another thread's `Ref.set` of a reference to `w` into `x` (`-2`)

The same failure with no window: the caller's frame holds one reference
to `w`, another thread the other (`w` at `-2`), and `x` holds a scalar
(`gR₀`, `disc_R`). The other thread's `Ref.set x w` (`EnvStepP.write`)
stores its reference into `x`, leaving `g₀`: the call, holding nothing,
reads `w` through `x` at `-2`. -/

/-- `x` holding a scalar. -/
def gR₀ : Obj := (gPHdr, .sealed .ref 16 [1])

def lR : List (Nat × Obj) := [(0x40, box (-2)), (0x100, gR₀)]

def gR : GState := ⟨VK lR, readerOf lR, heldOf [(0x40, 2)], [], [], [], [], [], [], []⟩

def σR : RunState := ⟨gR, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- The references the set stores (`w`'s) and releases (none). -/
def cR : Nat → Nat := fun y => gbP.2.refs.count y

def pR : Nat → Nat := fun y => gR₀.2.refs.count y

theorem cR_eq (y : Nat) : cR y = if y = 0x40 then 1 else 0 := by
  by_cases h : y = 0x40
  · subst h; decide
  · simp only [h, ↓reduceIte]
    show List.count y [0x40] = 0
    simp [Ne.symm h]

theorem pR_eq (y : Nat) : pR y = 0 := by
  simp [pR, gR₀, ObjBody.refs, IsScalar]

theorem wfR : (VK lR).WF A (readerOf lR) := wfK (a := box (-2)) (b := gR₀) (by decide) (by decide) (by decide)

theorem laidR : σR.Laid A hfK := RunState.Laid.of_laid wfR.laid

theorem VR_eq : VK l₀ = { VK lR with heap := (VK lR).heap.set 0x100 (gR₀.1, gbP.2) } := by
  simp only [VK]
  congr 1
  funext x
  by_cases e : x = 0x100
  · subst e; rfl
  · by_cases e1 : x = 0x40
    · subst e1; rfl
    · simp [l₀, lR, LeanHeap.set, LeanHeap.ofList, List.lookup, e, beq_false_of_ne e,
        beq_false_of_ne e1]

theorem writesR : WritesOnly (readerOf lR) (readerOf l₀) 0x100 (Obj.extent gR₀) := fun x hx => by
  have e0 : (box (-2)).encode.length = 16 := by decide
  have e1 : gbP.encode.length = 16 := by decide
  have e2 : gR₀.encode.length = 16 := by decide
  have e3 : gR₀.extent = 16 := by decide
  show readerOf l₀ x = readerOf lR x
  rw [e3] at hx
  rcases hx with hx | hx
  · have h : ¬ 256 ≤ x := by omega
    simp [readerOf, l₀, lR, List.find?, h]
  · have h0 : ¬ x < 64 + 16 := by omega
    have h1 : ¬ x < 256 + 16 := by omega
    simp [readerOf, l₀, lR, List.find?, e0, e1, e2, h0, h1]

/-- What the caller retains: `w` alone, a box. -/
theorem retainedR {x : Nat} (h : Retained hfK gR x) : x = 0x40 := by
  induction h with
  | @root r hr =>
    by_cases e : r = 0x40
    · exact e
    · rw [hfK_ne e] at hr; exact absurd hr (by decide)
  | edge _ ho hlt _ ih =>
    subst ih; cases ho
    simp [RelySteps.box, ObjBody.refs, ObjBody.fields] at hlt

theorem disc_R : Discipline QK hfK σR where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lR) (hl := [(0x40, 2)]) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + hfK q ≤ heldOf [(0x40, 2)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfK_ne e]
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + hfK q ≤ heldOf [(0x40, 2)] q
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfK_ne e]
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lR
  present a ha := by subst ha; rfl
  notDeleting _ _ h := by cases h
  retained a o ha _ _ := by subst ha; exact .root (by decide)
  owned a o ha ho h := by subst ha; cases ho; exact absurd h (by decide)
  staleSource _ _ h := absurd h (by simp [σR, gR])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σR, gR]) fun _ _ => by simp [σR, gR]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem changedR {x : Nat} (hx : gR.Changed g₀ x) : x = 0x100 := by
  rcases GState.Changed.heap_or_eq (s' := g₀) laidR.1 (a := 0x100) rfl (Nat.le_refl _) writesR hx
    with h | h
  · refine Classical.byContradiction fun e => h ?_
    show (VK l₀).heap x = (VK lR).heap x
    rw [VR_eq]; simp [LeanHeap.set, e]
  · exact h

theorem heapR_ne {x : Nat} (e : x ≠ 0x100) : σ₀.g.V.heap x = σR.g.V.heap x := by
  show (VK l₀).heap x = (VK lR).heap x
  rw [VR_eq]; simp [LeanHeap.set, e]

/-- **The `Ref.set` is another thread's step** (`EnvStepP.write`): `x`,
persistent, is not one the caller retains, and the stored `w` is
shared, the thread's own reference to it consumed. -/
theorem otherSet : OtherStep A [] QK hfK cR pR σR σ₀ := by
  refine ⟨.write (x := 0x100) (o := gR₀) (b := gbP.2) rfl .ref
      (fun h => by cases h) (fun h => by simp [QK] at h)
      (.inl fun h => absurd (retainedR (LRetained.retained_of_nil h rfl)) (by decide)) VR_eq
      (fun _ => rfl) (fun _ => rfl) (fun y => ?_) ?_ (fun _ => rfl) rfl rfl rfl
      (fun _ y hy => ?_) writesR (fun _ => wf₀.1.1 0x100 gbP rfl) rfl rfl (.inr (by decide)) rfl rfl
      (fun _ _ h => by cases h),
    RunState.notCall_of_nil rfl rfl fun q => ?_, fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hrc hx => ?_, fun x o o' y ho ho' hlt hu _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), OtherStep.staleRule_of fun _ _ _ _ => rfl,
    fun _ h => absurd h (GState.not_reserved_nil rfl _), fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by rw [GState.writers_nil rfl]; exact List.not_mem_nil), rfl, .inl rfl,
    GState.PendKept.of_nil rfl, fun _ _ => rfl⟩
  · show cR y ≤ heldOf [(0x40, 2)] y
    rw [cR_eq]
    by_cases e : y = 0x40
    · subst e; decide
    · simp [e]
  · funext y
    show heldOf [(0x40, 1)] y = heldOf [(0x40, 2)] y + pR y - cR y
    rw [pR_eq, cR_eq]
    by_cases e : y = 0x40
    · subst e; decide
    · simp [heldOf, List.lookup, e, beq_false_of_ne e]
  · rw [cR_eq] at hy
    by_cases e : y = 0x40
    · subst e; exact ⟨box (-2), rfl, by decide, GState.not_marked_nil rfl _⟩
    · simp [e] at hy
  · show cR q + 0 + hfK q ≤ heldOf [(0x40, 2)] q
    rw [cR_eq]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfK_ne e, e]
  · show cR q + 0 + hfK q + 0 + 0 + 0 ≤ heldOf [(0x40, 2)] q + _
    rw [cR_eq]
    by_cases e : q = 0x40
    · subst e; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
    · simp [hfK_ne e, e]
  · rcases hx with hx | hx
    · obtain rfl := changedR hx
      exact .inr (.inl (x_other σR gR₀ rfl rfl List.not_mem_nil))
    · rw [pR_eq] at hx; exact absurd hx (Nat.lt_irrefl 0)
  · by_cases e : x = 0x100
    · subst e
      cases hx
      by_cases ey : y = 0x40
      · subst ey; exact .inr (.inl (.root (.inl (by decide))))
      · simp [σR, gR, VK, lR, gR₀, LeanHeap.ofList, List.lookup, ObjBody.refs, ObjBody.fields,
          IsScalar, gbP, Ne.symm ey] at hy
    · rw [heapR_ne e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl := changedR hx
    cases ho; exact absurd hrc (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho; exact absurd hu (by decide)
    · rw [heapR_ne e, ho] at ho'; cases ho'; exact absurd hlt (Nat.lt_irrefl _)

/-- The call before the set: holding nothing, `x` holding a scalar. -/
def sR : CallState := ⟨VK lR, readerOf lR, fun _ => 0, [], []⟩

def sR₀ : CallState := sR.withView (VK l₀) (readerOf l₀)

def tR : CallState :=
  ⟨{ VK l₀ with heap := (VK l₀).heap.setRc 0x40 (incRefN (box (-2)).1.rc 1) },
    writeBytes (readerOf l₀) 0x40 (rcBytes (incRefN (box (-2)).1.rc 1)),
    fun q => sR₀.held q + if q = 0x40 then 1 else 0, [], []⟩

def evsR : List CallEvent := [.env (VK l₀) (readerOf l₀), .own tR]

theorem readsR : sR₀.Reads GK 0x40 :=
  .edge (.root (.inr rfl)) rfl (by decide)

theorem atR₀ : σ₀.At sR₀ :=
  ⟨rfl, rfl, rfl, (fun b => by simp [σ₀, sR₀, sR, CallState.withView]),
    (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩

/-- **No restart from before the set is at `IRestartsP`**: after it the
call reads `w`, of `Q₀`, at `-2`. -/
theorem not_restartsR (Fin : RunState → CallState → Prop) :
    ¬ IRestarts A [] QK QK hfK GK Fin σR sR evsR := fun h => by
  have hL := (h _ _ σ₀ otherSet rfl rfl disc₀ laid₀ (toks _ rfl rfl rfl) atR₀).1 tR [] rfl
  exact absurd (hL.protect 0x40 readsR rfl (box (-2)) rfl) (by decide)

theorem incR : IncRefN 0x40 1 sR₀.view sR₀.bytes (.ok (tR.view, tR.bytes)) :=
  ⟨box (-2), rfl, rfl,
    fun x hx => writeBytes_writesOnly (readerOf l₀) 0x40 _ x (by simpa [rcBytes] using hx),
    writeBytes_bytesAt _ _ _⟩

theorem runR (E : RuntimeEnv A) : IRun E GK sR evsR tR :=
  .env (.own (.retain readsR (by decide) incR) (.nil _))

theorem atR : σR.At sR :=
  ⟨rfl, rfl, rfl, (fun b => by simp [σR, sR]), (fun _ h => by cases h), (fun _ h => by cases h),
    List.nodup_nil⟩

theorem backedR : sR.view.Backed := fun c o ho _ => by
  rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨16, by decide⟩
  · exact ⟨16, by decide⟩

theorem restartOKR : RestartOK QK hfK GK σR sR where
  roots _ hg := by subst hg; exact .inr ⟨⟨gR₀, rfl, rfl⟩, List.not_mem_nil⟩
  protect c _ hq o ho := by
    subst hq; cases ho; decide
  ranges c o ho := by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩
  backed := backedR

theorem hevR : ∀ e ∈ evsR, (∃ t, e = .own t) ∨ ∃ V rd, e = .env V rd := by
  intro e he
  simp only [evsR, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- The set keeps allocator backing: `x` keeps its extent and kind. -/
theorem pbSet : OtherStepB A [] QK hfK cR pR σR σ₀ :=
  ⟨otherSet, keptK rfl fun x o o' ho ho' => by
    rcases heap_cases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ho' <;> decide⟩

/-- **From before the set the run is at `IRestartsRLe`**, and lifts. -/
theorem restartsLeR (E : RuntimeEnv A) :
    IRestartsRLe A [] QK QK (fun _ => False) hfK (OtherStepB A [] QK hfK) GK (fun _ _ => True) σR sR
      evsR :=
  IRun.iRestartsRLe_ownEnv hRB (fun _ h => h) (by decide) (runR E) hevR (fun _ _ _ _ _ _ _ => trivial)
    atR disc_R laidR (toks _ rfl rfl rfl) restartOKR

theorem liftsR (E : RuntimeEnv A) :
    ILiftsR A [] QK QK (fun _ => False) hfK (OtherStepB A [] QK hfK) GK (fun _ _ => True) σR sR evsR :=
  IRun.iLiftsRLe_ownEnv_all hRB (fun _ h => h) (by decide) (runR E) hevR (fun _ _ _ _ _ => trivial)
    atR disc_R laidR (toks _ rfl rfl rfl) restartOKR (fun _ => GState.callIdle_nil rfl)

/-- **The end is idle** (`IRun.iLiftsRLe_ownEnv`, its `Fin` a callback
given what the run carries to its end): from the idle `σR`, `Fin` is
asked only of end states idle if `σR` is, so idleness is a `Fin` it
proves, which `Fin` at every state of the discipline there would not
give. -/
theorem liftsR_idle (E : RuntimeEnv A) :
    ILiftsR A [] QK QK (fun _ => False) hfK (OtherStepB A [] QK hfK) GK (fun τ _ => τ.g.CallIdle) σR sR
      evsR :=
  IRun.iLiftsRLe_ownEnv hRB (fun _ h => h) (by decide) (runR E) hevR
    (fun _ _ _ _ _ _ hi => hi (GState.callIdle_nil rfl))
    atR disc_R laidR (toks _ rfl rfl rfl) restartOKR (fun _ => GState.callIdle_nil rfl)

end LeanObjectModelTests.IRunBuild
