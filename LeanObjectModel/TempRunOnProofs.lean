/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.TempRunOn
public import LeanObjectModel.OwnRelDisc

/-!
# The labelled temporary run's proof contract (OPSPLIT 3, OP3-5-TEMP)

Proof devices and theorems for `TempRunOn` (`LeanObjectModel/TempRunOn.lean`),
at any `Q₀` and `P`:
- `WrInv`, `WrInv.I`, `WrInv.mass`, `WrInv.StateOK`, `WrInv.stock`,
  `WrInv.Handoff`, `OwnGuards` and `WrLabOK`, **a writer family's inventory
  and obligations**: its writer component's validity, the parked and
  funded temporaries it holds, and, at each of its edges, the accounting
  kept valid, the stock moved by its events, its skips recorded and a
  skipped increment leaving the argument multi-threaded;
- **the release history, edge by edge**, from a state of the discipline
  (`DisciplineS Q P hf W s`):
  - every labelled own edge keeps a protected argument multi-threaded,
    above `LEAN_RC_STUCK_ST` (`TempLabel.mtBand`, through
    `OwnStepS.mtBand_S` at any attribution of the call's writers and
    `OwnRel.mtBand_S`), and so does every other thread's edge
    (`OtherStepT.mtBand_S`). For the own steps the argument is not lent
    (`Q₀ a`), with `DisciplineS.ownStepM`'s premises `Q₀ ⊆ Q` and
    `Q \ Q₀` the caller's: a lent object's count may move by the call's
    marking (`LentMark`);
  - every labelled own edge records its events' skips in the ledger and
    keeps the ledger's skips (`TempLabel.skips`, the writer arm's from the
    writer family), and so does every other thread's edge
    (`OtherStepT.count_le_S`);
  - with a skipped increment in the ledger, `GState.LedgerWF.bound` puts
    the count at or below `LEAN_RC_STICKY_DROP`, so no release check of
    the argument passes (`OwnRel.check_of_skip`), and every atomic drop at
    a multi-threaded count finds it in the never-freed band and records
    its skip (`TempLabel.dropsSkip`). A release check's temporary drop
    passed its test, so records no skip (`tempEntry_pass`);
- **the scalar fill's obligations** (`scalarFill_ok`: `WrLabOK` for
  `ScalarFillLab` at the inventory `scalarInv`, every live writer of the
  call's a scalar fill owing nothing): a fill's step, its operation shapes
  `FillForm`, is the operation's start, store or finish
  (`PendStepX.fillForm`: nothing consumed, produced or logged, only the
  destination written, its references kept), the call's writer arm
  (`OwnStepS.mine_of_fillForm`), parking nothing but at its destination
  (`FillForm.callPark`); holders survive it (`Holder.frameRefs`);
- **writer edges**: a writer step of the call's, its start, store,
  finish, settlement or landing, is one (`OwnStepS.writer_writerEdge`,
  `WriterSettle.writerEdge`, `WriterLand.writerEdge`, through
  `WriterEdge.of_count`), and an own step that is none is one of the forms
  attributing the call no writer (`OwnStepS.cases_of_not_writerEdge`);
  an edge keeping the writers and opening no check is none
  (`WriterEdge.not_of_writers`), the release steps among them
  (`OwnRel.check_notW`, `commit_notW`, `final_notW`);
- **the accounting, edge by edge**: a labelled own edge keeps the
  accounting valid and moves the stock by its events
  (`TempLabel.stateOK`), another thread's edge keeps both
  (`OtherStepT.stateOK`), at any `Q₀`, `P` and index, from the
  discipline. The holders are kept by the own steps that are no writer
  edges (`OwnStepS.notW_keepHolder`, `notW_newHolder`, through
  `OwnStepM.keepHolderB`, `newHolderB`), by the release steps
  (`OwnRel.check_keepHolder`, `commit_keepHolder`, `final_keepHolder`)
  and by the other threads' edges (`OtherStepT.keepHolderS`, through
  `OtherStepP.keepHolderB`), and stay off the successor index
  (`WriterEdge.not_mem_callW`, `not_mem_callW_of_none`);
- **the release history at one edge, the writer arm discharged by the
  writer family**: the events' skips recorded (`TempLabel.skipsOK`), and
  a skipped increment logged on the edge leaving the argument
  multi-threaded (`TempLabel.mtBand_skip`, through `OwnStepS.notW_stQ`
  and `OwnStepM.stQ` at any `Q₀`).

Nothing here is trusted.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The writer family's inventory and obligations -/

/-- **A writer family's temporary inventory** (not trusted: a proof
device): what its writer component says is valid at an index and state,
the references to the tracked argument it parks at each destination, and
the slots (destination, index) its writers have funded. -/
structure WrInv (Wr : Type) where
  valid : List Nat → RunState → Wr → Prop
  parkAt : Wr → Nat → Nat
  funded : Wr → List (Nat × Nat)

namespace WrInv

variable {Wr : Type} (inv : WrInv Wr) (a : Nat)

/-- The inventory's validity: `valid`, each destination's parks within the
call's writers' parked references to `a` there, and distinct funded keys,
each a slot to `a` a live writer of the call's stored and owes nothing on. -/
def I (W : List Nat) (s : RunState) (wr : Wr) : Prop :=
  inv.valid W s wr ∧
  (∀ d, inv.parkAt wr d ≤ s.g.callPark (fun x => x ∈ W ∧ x = d) a) ∧
  (inv.funded wr).Nodup ∧
  ∀ k ∈ inv.funded wr, ∃ w ∈ liveWriters W s.g,
    w.dst = k.1 ∧ k.2 < w.cursor ∧ k.2 ∉ w.out ∧ s.g.slotWord k.1 k.2 = a

/-- The inventory's mass: the parks at the live writers' destinations and
the funded slots. -/
def mass (W : List Nat) (s : RunState) (wr : Wr) : Nat :=
  ((liveWriters W s.g).map fun w => inv.parkAt wr w.dst).sum + (inv.funded wr).length

/-- The accounting is valid: the inventory, the direct temporaries among
the call's references, the holders distinct holders other than `a` and off
the index. -/
def StateOK (W : List Nat) (s : RunState) (t : TempPh Wr) : Prop :=
  inv.I a W s t.wr ∧ t.n ≤ s.mine a ∧ t.S.Nodup ∧ ∀ q ∈ t.S, Holder s q ∧ q ≠ a ∧ q ∉ W

/-- The temporaries the accounting holds: direct, in holders, in the
inventory. -/
def stock (W : List Nat) (s : RunState) (t : TempPh Wr) : Nat :=
  t.n + edgesFrom s.g.V.heap t.S a + inv.mass W s t.wr

/-- A new holder is a finished writer's destination, its funded keys
exactly its slots to `a`. -/
def Handoff (W : List Nat) (s s' : RunState) (t t' : TempPh Wr) : Prop :=
  ∀ d ∈ t'.S, d ∉ t.S → ∃ w ∈ liveWriters W s.g, w.dst = d ∧ d ∉ s.g.callW W s'.g ∧
    w.cursor = w.size ∧ w.out = [] ∧
    (((inv.funded t.wr).filter fun k => k.1 = d).map (·.2)).Perm
      ((List.range w.cursor).filter fun j => s'.g.slotWord d j = a)

end WrInv

/-- `GRunS.SeqOn.own`'s three guards (not trusted: a proof device). -/
def OwnGuards (tid : Nat) (W : List Nat) (s s₁ : RunState) : Prop :=
  (∀ a, 0 < s.g.pend.count (.staleCheck tid a) →
    s₁.g.pend.count (.staleCheck tid a) < s.g.pend.count (.staleCheck tid a)) ∧
  ((∃ w ∈ s.g.writers, w.dst ∈ W) → s₁.g.pend ≠ s.g.pend) ∧
  ((∃ w ∈ s.g.writers, w.dst ∈ W) → (∃ a, 0 < s.g.pend.count (.staleCheck tid a)) →
    s₁.g.writers ≠ s.g.writers)

/-- **A writer family's obligations** (not trusted: a proof device): its
inventory valid at entry, framed by the edges that are not its, and, at
each of its edges, the accounting kept valid, the old holders kept, the
new ones handed over, the stock moved by the events, the events' skips
recorded in the ledger, and a skipped increment leaving `a`
multi-threaded. -/
structure WrLabOK (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat)
    (hf : Nat → Nat) (a : Nat) (Φ Wr : Type) (relOf : Φ → Option (Nat × Int × Bool))
    (WrLab : WrLabel Φ Wr) (inv : WrInv Wr) (wr₀ : Wr) : Prop where
  init : ∀ {s : RunState}, DisciplineS Q P hf [] s → inv.I a [] s wr₀
  frameOwn : ∀ {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState}
      {t t' : TempPh Wr} {ev : List TempEv},
      DisciplineS Q P hf W s → inv.I a W s t.wr → OwnGuards tid W s s' →
      TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev →
      ¬ WriterEdge tid W s s' →
      inv.I a (s.g.callW W s'.g) s' t'.wr ∧
        inv.mass (s.g.callW W s'.g) s' t'.wr = inv.mass W s t.wr
  frameEnv : ∀ {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {wr : Wr},
      DisciplineS Q P hf W s → inv.I a W s wr →
      OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s' →
      inv.I a (s'.g.keepW W) s' wr ∧ inv.mass (s'.g.keepW W) s' wr = inv.mass W s wr
  writer : ∀ {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState}
      {t t' : TempPh Wr} {ev : List TempEv},
      DisciplineS Q P hf W s → DisciplineS Q P hf (s.g.callW W s'.g) s' →
      inv.StateOK a W s t → OwnGuards tid W s s' →
      GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → WriterEdge tid W s s' →
      WrLab a W φ c p s s' φ' t t' ev →
      inv.StateOK a (s.g.callW W s'.g) s' t' ∧
      (∀ q ∈ t.S, q ∈ t'.S ∧ s'.g.V.heap q = s.g.V.heap q) ∧
      inv.Handoff a W s s' t t' ∧
      (inv.stock a (s.g.callW W s'.g) s' t' : Int) =
        inv.stock a W s t + tempExcess (ev.map TempEv.kind) ∧
      (∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
        s.g.L.count y + (tempEvSkips a ev).count y ≤ s'.g.L.count y) ∧
      (InFlight.skippedInc a ∈ tempEvSkips a ev → s'.g.MtBand a)

/-! ## The release history -/

/-- **No passing release check after a skipped increment**: with a skipped
increment of `a` in the ledger, `GState.LedgerWF.bound` puts `a`'s count
at or below `LEAN_RC_STICKY_DROP` (or persistent), where a release check's
passed test (`LEAN_RC_STICKY_DROP < rcT < 0`) cannot read it. -/
theorem OwnRel.check_of_skip {Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
    {a : Nat} {rcT : Int} {c p : Nat → Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (hs : InFlight.skippedInc a ∈ s.g.L) :
    ¬ OwnRel A tid hf W (.check a rcT) c p s s' := fun h => by
  cases h with
  | check _ _ _ obj obs _ lo hi =>
    rcases hd.ledgerWF.bound a _ obj (.inl hs) with h0 | h0
    · omega
    · have : (0 : Int) ≤ s.g.pendRel a := Int.natCast_nonneg _
      omega

/-! ## Steps keeping `a` multi-threaded -/

theorem GState.MtBand.of_relyCount {g g' : GState} {a : Nat} {held : Nat} (hb : g.MtBand a)
    (hc : ∀ o o', g.V.heap a = some o → g'.V.heap a = some o' → o.1.rc < 0 →
      RelyCount held o.1.rc o'.1.rc)
    (hlive : (g'.V.heap a).isSome) : g'.MtBand a := by
  obtain ⟨o, ho, h1, h2⟩ := hb
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp hlive
  have hr := hc o o' ho ho' h2
  unfold RelyCount at hr
  split at hr
  · exact ⟨o', ho', hr.1, hr.2.1⟩
  · next hn => exact absurd ⟨h1, h2⟩ hn

theorem GState.MtBand.of_heap {g g' : GState} {a : Nat} (hb : g.MtBand a)
    (hk : ∀ o, g.V.heap a = some o → o.1.rc < 0 → g'.V.heap a = g.V.heap a) : g'.MtBand a := by
  obtain ⟨o, ho, h1, h2⟩ := hb
  exact ⟨o, by rw [hk o ho h2]; exact ho, h1, h2⟩

/-- **An operation's step changing only writer records changes no
multi-threaded count**: it is a start or a finish, which keep the view, or
a store, which writes its destination, an `rc = 1` array. -/
theorem PendStepX.writerOnly {c p : Nat → Nat} {g g' : GState} (step : PendStepX A c p g g')
    (hno : ∀ op, (∀ w, op ≠ .writer w) → g'.pend.count op = g.pend.count op) :
    (∀ x o, g.V.heap x = some o → o.1.rc < 0 → g'.V.heap x = g.V.heap x) ∧
      ∀ y, g.L.count y ≤ g'.L.count y := by
  have hmap0 : ∀ (l : List PendingOp) (x y : PendingOp), y ≠ x →
      (l.map fun op => if op = x then y else op).count x = 0 := fun l x y hxy =>
    List.count_eq_zero.mpr fun hm => by
      obtain ⟨b, -, e⟩ := List.mem_map.mp hm
      by_cases hb : b = x
      · simp only [hb, ↓reduceIte] at e; exact hxy e
      · simp only [hb, ↓reduceIte] at e
  cases step with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV _ hL => exact ⟨fun _ _ _ _ => by rw [hV], fun _ => by rw [hL]; exact Nat.le_refl _⟩
  | @store _ _ w h cap xs a hmem _ hdst _ _ _ _ _ hV _ hL _ _ _ _ _ _ _ _ _ hrc =>
    refine ⟨fun x o hx hneg => ?_, fun y => ?_⟩
    · rw [hV]
      by_cases e : x = w.dst
      · subst e; rw [hdst] at hx; cases hx; simp only at hneg; omega
      · simp [LeanHeap.set, e]
    · rw [hL]; split
      · rw [List.count_append]; omega
      · exact Nat.le_refl _
  | finish _ _ _ _ _ hV _ _ hL => exact ⟨fun _ _ _ _ => by rw [hV], fun _ => by rw [hL]; exact Nat.le_refl _⟩
  | @begin _ _ a n l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @commit _ _ a n l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getOpen _ _ x v _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @getInc _ _ x v l hmem _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCheck _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCommit _ _ x v l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .checked l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getSkip _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getClose _ _ x v _ _ l hmem _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ =>
    have := hno (.refGet x v .incd l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @relCommit _ _ t a _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relAbort _ _ t a hmem _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @staleCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.staleCheck t a) fun _ e => by cases e
    rw [hp] at this; simp at this

section OwnBand

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
  {c p : Nat → Nat} {s s' : RunState}

/-- **Another thread's step, split at a stale check's retirement, keeps
`DisciplineS` at both parts** (`OtherStepT.legacy`'s second form, each
part by `DisciplineS.otherStepP`): the erased record is a check, so the
writers' records and the get records count the same at its two sides. -/
theorem DisciplineS.legacy_split {t' b : Nat} {s₂ : RunState} (hd : DisciplineS Q P hf W s)
    (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s') (hcw₂ : s₂.callWin = s'.callWin)
    (hP₁ : OtherStepP A Ψ Q P hf c p s s₂) (hP₂ : OtherStepP A Ψ Q P hf (fun _ => 0) (fun _ => 0) s₂ s')
    (he : s'.g.pend = s₂.g.pend.erase (.staleCheck t' b)) :
    (Rely (fun a => Q a ∧ ¬ P a) hf s.g.V.heap s₂.g.V.heap ∧ DisciplineS Q P hf W s₂ ∧
      ∀ a o o', Q a → s.g.V.heap a = some o → s₂.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc) ∧
    (Rely (fun a => Q a ∧ ¬ P a) hf s₂.g.V.heap s'.g.V.heap ∧ DisciplineS Q P hf W s' ∧
      ∀ a o o', Q a → s₂.g.V.heap a = some o → s'.g.V.heap a = some o' → o.1.rc < 0 →
        RelyCount (hf a) o.1.rc o'.1.rc) := by
  have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
    rw [he, List.count_erase]; simp
  have hg : ∀ y (op : PendingOp), op.getWord? y ≠ none →
      s'.g.pend.count op = s₂.g.pend.count op := fun y op hop => by
    rw [he, List.count_erase]
    have : (PendingOp.staleCheck t' b == op) = false := by
      rw [beq_eq_false_iff_ne]; intro e; subst e; exact hop rfl
    simp [this]
  have H₁ := hd.otherStepP hP₁ (fun w hw => by rw [← hc w]; exact h.callWriters w hw)
    (hcw₂.trans h.callWin) fun y hy op hop => by rw [← hg y op hop]; exact h.callWinRec y hy op hop
  exact ⟨H₁, H₁.2.1.otherStepP hP₂ (fun w _ => hc w) hcw₂.symm fun y _ op hop => hg y op hop⟩

/-- **The call's get keeps every multi-threaded count multi-threaded**: its
open and close write the ref's slot, keeping its header, and its advance
moves the word's count as another thread's would (`PendStepX.adv_facts`,
an `RCMove`), keeping every object. -/
theorem OwnGet.mtBand {cw : Nat → Prop} {x w : Nat}
    (g : OwnGet A Q tid cw hf c p s s' x w) {a : Nat} (hb : s.g.MtBand a) : s'.g.MtBand a := by
  obtain ⟨cg, pg, hst⟩ := g.step
  obtain ⟨o, ho, h1, h2⟩ := hb
  rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, -, l, hm, e, -⟩
  · obtain ⟨hh, size, hx, -, -, -, -, -, -, -, hV, -⟩ := hst.open_inv e
    by_cases hax : a = x
    · subst hax; rw [hx] at ho; cases ho
      exact ⟨(hh, .sealed .ref size [0]), by rw [hV]; simp [LeanHeap.set], h1, h2⟩
    · exact ⟨o, by rw [hV]; simp [LeanHeap.set, hax, ho], h1, h2⟩
  · obtain ⟨-, hmv, hlive, -⟩ := hst.adv_facts hm hadv e
    obtain ⟨o', ho'⟩ := hlive a o ho
    obtain ⟨-, h3, -⟩ := (hmv.2.2 a o o' ho ho').2 h2
    refine ⟨o', ho', ?_, (((hmv.2.2 a o o' ho ho').2 h2).1)⟩
    rcases h3 with e3 | e3
    · rw [e3]; exact h1
    · exact e3
  · obtain ⟨hh, size, hx, -, -, -, hV, -⟩ := hst.close_inv hm e
    by_cases hax : a = x
    · subst hax; rw [hx] at ho; cases ho
      exact ⟨(hh, .sealed .ref size [w]), by rw [hV]; simp [LeanHeap.set], h1, h2⟩
    · exact ⟨o, by rw [hV]; simp [LeanHeap.set, hax, ho], h1, h2⟩

/-- **The call's own step keeps a protected count multi-threaded**, at any
attribution of its writers: a legacy step by the discipline's count rely
(`DisciplineS.ownStepM`, `a` not lent), a checked landing by its guard
(`CheckedLand.mtBand`), a test, a stale skip or a writer's start, store or
finish by keeping every multi-threaded entry, a writer's settlement by
`WriterSettle.heap_fwd`, a get by `OwnGet.mtBand`. -/
theorem OwnStepS.mtBand_S {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) {a : Nat} (ha : Q₀ a)
    (hb : s.g.MtBand a) : s'.g.MtBand a := by
  have leg : ∀ {W' : List Nat} {u u' : RunState}, OwnStepM A Ψ Q₀ Q hf c p u u' →
      u.callWin = none → u'.callWin = none →
      DisciplineS Q P hf W' u → u.g.MtBand a → u'.g.MtBand a := fun hm hnw hnw' hdu hbu => by
    obtain ⟨-, hd', -, hc⟩ := hdu.ownStepM hm hQ₀ hM hnw hnw'
    exact hbu.of_relyCount (fun o o' ho ho' hn =>
      (hc a o o' (hQ₀ a ha) ho ho' hn).resolve_right fun h => h.1 ha) (hd'.present a (hQ₀ a ha))
  by_cases hw : s.callWin.isSome ∨ s'.callWin.isSome
  · obtain ⟨_, _, g⟩ := h.win hw
    exact g.mtBand hb
  have hnw : s.callWin = none := Option.not_isSome_iff_eq_none.mp fun e => hw (.inl e)
  have hnw' : s'.callWin = none := Option.not_isSome_iff_eq_none.mp fun e => hw (.inr e)
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle) hnw hnw' hd hb
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend) hnw hnw' hd hb
    · obtain ⟨x₀, o₀, hx₀, hx₀', hn⟩ : ∃ x o, s.g.V.heap x = none ∧ s'.g.V.heap x = some o ∧
          ¬ (ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o) :=
        Classical.byContradiction fun hc => hr fun x o hx hx' =>
          Classical.byContradiction fun hno => hc ⟨x, o, hx, hx', hno⟩
      obtain ⟨_, rd₀, -, -, -, hobj, hzp⟩ := (reads x₀ o₀ hx₀ hx₀').resolve_left hn
      obtain ⟨-, hstep⟩ := step.withRd hx₀ hx₀'
      have hm : OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := rd₀ } }
          { s' with g := { s'.g with rd := rd₀ } } :=
        .alloc (hstep rd₀) consumed mine
          (fun b hb hnm => ⟨(others b hb hnm).1, (others b hb hnm).2.1, fun _ _ _ => rfl⟩)
          mineTok hfTok
          (fun x o hx hx' => by
            have hx₁ : s.g.V.heap x = none := hx
            have hx₁' : s'.g.V.heap x = some o := hx'
            have e := step.new_unique hx₀ hx₀' hx₁ hx₁'
            subst e
            rw [hx₀'] at hx₁'; cases hx₁'
            exact ⟨hobj, hzp⟩)
          stQ marks idle pend
      have hb' := leg hm hnw hnw' (hd.withRd rd₀) hb
      exact hb'
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact leg (.update step own priv consumed mine mineTok hfTok idle keeps) hnw hnw' hd hb
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend) hnw hnw' hd hb
  | refx h => exact leg (.refx h) hnw hnw' hd hb
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact leg (.walk step others calls one mine mineTok hfTok c0 p0) hnw hnw' hd hb
  | check step rec =>
    rw [(step.check_frame rec).1]; exact hb
  | land step => exact step.mtBand hb
  | staleSkip step => exact hb.of_heap fun _ _ _ => by rw [step.heap_eq]
  | writer step own =>
    exact hb.of_heap fun o ho hn => (step.writerOnly (fun op hop =>
      Classical.byContradiction fun hne => by
        obtain ⟨w, e, -⟩ := own op hne; exact hop w e)).1 a o ho hn
  | writerSettle step =>
    obtain ⟨o, ho, h1, h2⟩ := hb
    obtain ⟨o', ho', hbody, -, -, hrc⟩ := step.heap_fwd ho
    have hrc' : o'.1.rc = o.1.rc := hrc.resolve_left (by omega)
    exact ⟨o', ho', by rw [hrc']; exact h1, by rw [hrc']; exact h2⟩
  | writerLand step =>
    obtain ⟨-, s₁, hcl, htake⟩ := step
    obtain ⟨o, ho, h1, h2⟩ := hcl.mtBand hb
    exact ⟨o, by rw [htake.1]; exact ho, h1, h2⟩
  | get g => exact g.mtBand hb

/-- **Another thread's step keeps a protected count multi-threaded**, at
any index of the call's writers and any `P`: its legacy forms by the
discipline's count rely (`DisciplineS.otherStepP`), a writer's partial
landing as a checked landing. -/
theorem OtherStepT.mtBand_S (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s')
    (hd : DisciplineS Q P hf W s) {a : Nat} (ha : Q a) (hb : s.g.MtBand a) : s'.g.MtBand a := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b, he⟩ | ⟨t', w, b, k, -, hl⟩
  · obtain ⟨-, hd', hc⟩ := hd.otherStepP hP hkeep h.callWin h.callWinRec
    exact hb.of_relyCount (fun o o' ho ho' hn => hc a o o' ha ho ho' hn) (hd'.present a ha)
  · obtain ⟨⟨-, hd₂, hc₁⟩, ⟨-, hd', hc₂⟩⟩ := hd.legacy_split h hcw₂ hP₁ hP₂ he
    exact (hb.of_relyCount (fun o o' ho ho' hn => hc₁ a o o' ha ho ho' hn) (hd₂.present a ha)).of_relyCount
      (fun o o' ho ho' hn => hc₂ a o o' ha ho ho' hn) (hd'.present a ha)
  · obtain ⟨-, s₁, hcl, htake⟩ := hl
    obtain ⟨o, ho, h1, h2⟩ := hcl.mtBand hb
    exact ⟨o, by rw [htake.1]; exact ho, h1, h2⟩

/-- **The call's release steps keep a protected count multi-threaded**: a
check keeps the view (`OwnRel.check_eq`); a nonfinal landing raises its
target's count from below `-1`, staying negative, and keeps the rest; the
final landing is, after the record's reference returns to the call, the
call's whole drop, moving the counts as a legacy own step does
(`OwnRel.final_mut`). -/
theorem OwnRel.mtBand_S {act : RelAct} (h : OwnRel A tid hf W act c p s s')
    (hd : DisciplineS Q P hf W s) {a : Nat} (ha : Q a) (hb : s.g.MtBand a) : s'.g.MtBand a := by
  cases act with
  | check b rcT => rw [h.check_eq]; exact hb
  | commit b =>
    cases h with
    | @commit _ _ _ ob _ _ _ obj lo hi _ _ update =>
      obtain ⟨o₁, ho₁, hV, -⟩ := update
      rw [obj] at ho₁; cases ho₁
      obtain ⟨o, ho, h1, h2⟩ := hb
      by_cases e : a = b
      · subst e
        rw [obj] at ho; cases ho
        refine ⟨({ ob.1 with rc := ob.1.rc + 1 }, ob.2), by rw [hV]; simp [LeanHeap.setRc, obj], ?_, ?_⟩
        · show Layout.rcStuckSt < ob.1.rc + 1; omega
        · show ob.1.rc + 1 < 0; omega
      · exact ⟨o, by rw [hV]; simp [LeanHeap.setRc, e, ho], h1, h2⟩
  | final b =>
    obtain ⟨-, hd', -, hc⟩ := h.final_mut hd
    exact hb.of_relyCount (fun o o' ho ho' hn =>
      (hc a o o' ha ho ho' hn).resolve_right fun h => h.1 ha) (hd'.present a ha)

end OwnBand

/-! ## Steps keeping the ledger's skips -/

section Skips

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
  {c p : Nat → Nat} {s s' : RunState}

/-- **A get's advance, on the ledger**: it keeps every entry but an
increment in flight, an increment appending its skips, a test an
`incPending`, a skip a skipped increment, and a landing retiring an
`incPending`; and it changes no entry about anything but its word
(`PendStepX.adv_facts`' cases). -/
theorem PendStepX.adv_L {c p : Nat → Nat} {g g' : GState} {x w : Nat} {l : Lender}
    {b b' : WinPhase} (h : PendStepX A c p g g') (hmem : .refGet x w b l ∈ g.pend)
    (hadv : WinPhase.Advance b b')
    (hpend : g'.pend = g.pend.map fun op => if op = .refGet x w b l then .refGet x w b' l else op) :
    (∀ y : InFlight, (∀ q, y ≠ .incPending q) → g.L.count y ≤ g'.L.count y) ∧
      ∀ y : InFlight, IsScalar w ∨ y.target ≠ w → g'.L.count y = g.L.count y := by
  have hne : PendingOp.refGet x w b' l ≠ .refGet x w b l := fun e => by
    cases e; rcases hadv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  have hlen := congrArg List.length hpend
  simp only [List.length_map] at hlen
  have hcons : ∀ {op : PendingOp}, g'.pend = op :: g.pend → False := fun e => by
    rw [e] at hlen; simp at hlen
  have herase : ∀ {op : PendingOp}, g'.pend = g.pend.erase op → op ∈ g.pend → False := fun e hm => by
    rw [e, List.length_erase_of_mem hm] at hlen
    have := List.length_pos_of_mem hm; omega
  have hmapW : ∀ {y y' : EdgeWriter},
      g'.pend = g.pend.map (fun e => if e = .writer y then .writer y' else e) → False := fun e => by
    have := (PendingOp.map_replace_eq hmem hne (hpend.symm.trans e)).1; cases this
  -- one appended or retired entry about the word
  have h1 : ∀ (e y : InFlight), e.target = w → ¬ IsScalar w → (IsScalar w ∨ y.target ≠ w) →
      [e].count y = 0 := fun e y he hs hy =>
    List.count_eq_zero.mpr fun hm => by
      rw [List.mem_singleton.mp hm] at hy
      rcases hy with hy | hy
      · exact hs hy
      · exact hy he
  cases h
  case getInc x' w' l' h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h10)
    cases e1; cases e2
    by_cases hs : IsScalar w
    · obtain ⟨-, -, hL⟩ := h2 hs
      exact ⟨fun y _ => Nat.le_of_eq (by rw [hL]), fun y _ => by rw [hL]⟩
    · obtain ⟨o, -, -, -, -, -, -, hL, -⟩ := h3 hs
      refine ⟨fun y _ => by rw [hL, List.count_append]; omega, fun y hy => ?_⟩
      have : (List.replicate (incSkipped o.1.rc 1) (InFlight.skippedInc w)).count y = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.eq_of_mem_replicate hm] at hy
          rcases hy with hy | hy
          · exact hs hy
          · exact hy rfl
      rw [hL, List.count_append, this, Nat.add_zero]
  case getCheck x' w' l' o h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h17)
    cases e1; cases e2
    refine ⟨fun y _ => by rw [h11, List.count_append]; omega, fun y hy => ?_⟩
    rw [h11, List.count_append, h1 _ y rfl ‹¬ IsScalar w› hy, Nat.add_zero]
  case getCommit x' w' l' o L₀ h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h18)
    cases e1; cases e2
    have hP : g.L.Perm (L₀ ++ [.incPending w]) := ‹_›
    have hL' : g'.L = L₀ := ‹_›
    refine ⟨fun y hi => ?_, fun y hy => ?_⟩
    · have h0 : [InFlight.incPending w].count y = 0 :=
        List.count_eq_zero.mpr fun hm => hi w (List.mem_singleton.mp hm)
      rw [hL', hP.count_eq, List.count_append]; omega
    · rw [hL', hP.count_eq, List.count_append, h1 _ y rfl ‹¬ IsScalar w› hy, Nat.add_zero]
  case getSkip x' w' l' o h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    obtain ⟨e1, e2⟩ := PendingOp.map_replace_eq hmem hne (hpend.symm.trans h16)
    cases e1; cases e2
    refine ⟨fun y _ => by rw [h10, List.count_append]; omega, fun y hy => ?_⟩
    rw [h10, List.count_append, h1 _ y rfl ‹¬ IsScalar w› hy, Nat.add_zero]
  all_goals exfalso
  all_goals first
    | exact hcons ‹_›
    | exact herase ‹_› ‹_›
    | exact hmapW ‹_›

/-- The call's legacy step keeps every ledger entry that discounts no
edge (`OwnStep.count_le`, at any `Q₀`). -/
theorem OwnStepM.count_le_S (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) {y : InFlight}
    (hy : y.src = none) : s.g.L.count y ≤ s'.g.L.count y := by
  rcases h.facts_or hinv with hF | hw
  · exact (hF.ledger fun _ => False).count_le hy
  · obtain ⟨N, hW⟩ := hw.step.writes
    exact hW.ledger.1.count_le hy

/-- `OwnStepS.count_le_S`, `count_le_S_notGet` and `count_le_S_noWin` in
one: the increment in flight excluded only when the step is a get inside
an open window (the get's advance, its only arm that retires one). -/
theorem OwnStepS.count_le_S_of {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s) {y : InFlight}
    (hy : y.src = none) (he : ∀ r b, y ≠ .edgeInc r b)
    (hi : (∃ x w, OwnGet A Q tid cw hf c p s s' x w ∧ s.callWin = some x) →
      ∀ b, y ≠ .incPending b) :
    s.g.L.count y ≤ s'.g.L.count y := by
  have hinv := hd.inv
  have leg : OwnStepM A Ψ Q₀ Q hf c p s s' → s.g.L.count y ≤ s'.g.L.count y :=
    fun hm => hm.count_le_S hinv hy
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle)
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend)
    · obtain ⟨x₀, o₀, hx₀, hx₀', hn⟩ : ∃ x o, s.g.V.heap x = none ∧ s'.g.V.heap x = some o ∧
          ¬ (ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o) :=
        Classical.byContradiction fun hc => hr fun x o hx hx' =>
          Classical.byContradiction fun hno => hc ⟨x, o, hx, hx', hno⟩
      obtain ⟨_, rd₀, -, -, -, hobj, hzp⟩ := (reads x₀ o₀ hx₀ hx₀').resolve_left hn
      obtain ⟨-, hstep⟩ := step.withRd hx₀ hx₀'
      have hm : OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := rd₀ } }
          { s' with g := { s'.g with rd := rd₀ } } :=
        .alloc (hstep rd₀) consumed mine
          (fun b hb hnm => ⟨(others b hb hnm).1, (others b hb hnm).2.1, fun _ _ _ => rfl⟩)
          mineTok hfTok
          (fun x o hx hx' => by
            have hx₁ : s.g.V.heap x = none := hx
            have hx₁' : s'.g.V.heap x = some o := hx'
            have e := step.new_unique hx₀ hx₀' hx₁ hx₁'
            subst e
            rw [hx₀'] at hx₁'; cases hx₁'
            exact ⟨hobj, hzp⟩)
          stQ marks idle pend
      have := hm.count_le_S (hd.withRd rd₀).inv hy
      exact this
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact leg (.update step own priv consumed mine mineTok hfTok idle keeps)
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend)
  | refx h => exact leg (.refx h)
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact leg (.walk step others calls one mine mineTok hfTok c0 p0)
  | check step rec => rw [(step.check_frame rec).1]; exact Nat.le_refl _
  | land step =>
    obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := step.facts
    exact Nat.le_of_eq (by rw [hL])
  | staleSkip step =>
    obtain ⟨-, -, -, -, -, -, -, hL, -⟩ := step.facts
    rw [hL, List.count_append]; omega
  | writer step own =>
    exact (step.writerOnly (fun op hop => Classical.byContradiction fun hne => by
      obtain ⟨w, e, -⟩ := own op hne; exact hop w e)).2 y
  | @writerSettle w b k step =>
    obtain ⟨-, -, -, -, -, -, -, -, ⟨j, hL⟩, -⟩ := step.facts
    rw [hL, List.count_append, count_eraseN]
    have : (InFlight.edgeInc w.dst b == y) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun e => he _ _ e.symm
    simp [Ne.symm (he w.dst b)]
  | @writerLand w b k step =>
    exact Nat.le_of_eq (step.count_L (he _ _)).symm
  | get g =>
    obtain ⟨cg, pg, hst⟩ := g.step
    rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨hsx, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, -, l, hm, e, -⟩
    · obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := hst.open_inv e; rw [hL]; exact Nat.le_refl _
    · exact (hst.adv_L hm hadv e).1 y (hi ⟨_, _, g, hsx⟩)
    · obtain ⟨_, _, -, -, -, -, -, -, hL, -⟩ := hst.close_inv hm e; rw [hL]; exact Nat.le_refl _

/-- **The call's own step keeps every ledger entry that discounts no edge
and is no slot correction or increment in flight**, at any attribution of
its writers: a settlement erases slot corrections and appends skipped
increments, a landing erases slot corrections, a store may append one, a
get's landing retires an increment in flight (`PendStepX.adv_L`; without
`hi` the statement is false at the call's own get's landing: the test
`EpisodeReplayGet.count_le_S_needs_hi`). -/
theorem OwnStepS.count_le_S {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s) {y : InFlight}
    (hy : y.src = none) (he : ∀ r b, y ≠ .edgeInc r b) (hi : ∀ b, y ≠ .incPending b) :
    s.g.L.count y ≤ s'.g.L.count y :=
  h.count_le_S_of hd hy he fun _ => hi

/-- **Main's `OwnStepS.count_le_S` at a step that is no get**: main's
premises plus `hng`, an increment in flight included. Only the get's landing
retires one (`PendStepX.adv_L`), so every other arm keeps each such entry. -/
theorem OwnStepS.count_le_S_notGet {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s) {y : InFlight}
    (hng : ∀ x w, ¬ OwnGet A Q tid cw hf c p s s' x w)
    (hy : y.src = none) (he : ∀ r b, y ≠ .edgeInc r b) : s.g.L.count y ≤ s'.g.L.count y :=
  h.count_le_S_of hd hy he fun ⟨x, w, g, _⟩ => absurd g (hng x w)

/-- **Main's `OwnStepS.count_le_S` at a step taken with no window open**:
main's premises plus `hn`, an increment in flight included. A get's
advance, its only arm that retires one, runs inside an open window
(`OwnGet.phase`); an opening keeps every entry. -/
theorem OwnStepS.count_le_S_noWin {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s) {y : InFlight}
    (hn : s.callWin = none)
    (hy : y.src = none) (he : ∀ r b, y ≠ .edgeInc r b) : s.g.L.count y ≤ s'.g.L.count y :=
  h.count_le_S_of hd hy he fun ⟨_, _, _, e⟩ => absurd (hn.symm.trans e) (by simp)

/-- Another thread's legacy step keeps every ledger entry that discounts
no edge and is no acquisition in flight (`OtherStep.count_le`, at any
`P`). -/
theorem OtherStepP.count_le_S (h : OtherStepP A Ψ Q P hf c p s s') (hsh : s.g.DelShape)
    {y : InFlight} (hy : y.src = none) (he : ∀ r a, y ≠ .edgeInc r a) (hi : ∀ a, y ≠ .incPending a) :
    s.g.L.count y ≤ s'.g.L.count y := by
  obtain ⟨R, -, ⟨L₁, hL, hc₁, hsk⟩ | ⟨_, _, _, -, -, -, -, -, -, -, hc⟩ | ⟨-, hpl, -⟩, -⟩ :=
    h.step.ledger hsh
  · by_cases hk : ∃ b, y = .skippedInc b
    · obtain ⟨b, rfl⟩ := hk; exact hsk b
    · rw [hc₁ y fun b e => hk ⟨b, e⟩]
      rcases hL with hL | ⟨L₂, y', z, -, hL', -⟩
      · exact hL.count_le hy
      · rw [hL', List.count_append, List.count_append]; omega
  · exact Nat.le_of_eq (hc y fun z e => by subst e; cases hy).symm
  · exact hpl.count_le he hi

/-- **Another thread's step keeps every ledger entry that discounts no
edge and is no acquisition in flight**, at any index and `P`
(`OtherStepT.legacy`'s forms). -/
theorem OtherStepT.count_le_S (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s')
    (hd : DisciplineS Q P hf W s) {y : InFlight} (hy : y.src = none) (he : ∀ r a, y ≠ .edgeInc r a)
    (hi : ∀ a, y ≠ .incPending a) : s.g.L.count y ≤ s'.g.L.count y := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b, he'⟩ | ⟨t', w, b, k, -, hl⟩
  · exact hP.count_le_S hd.deletions hy he hi
  · obtain ⟨⟨-, hd₂, -⟩, -⟩ := hd.legacy_split h hcw₂ hP₁ hP₂ he'
    exact Nat.le_trans (hP₁.count_le_S hd.deletions hy he hi) (hP₂.count_le_S hd₂.deletions hy he hi)
  · exact Nat.le_of_eq (hl.count_L (he _ _)).symm

/-- A passing release test's count records no skip: above
`LEAN_RC_STICKY_DROP` and negative, a drop writes. -/
theorem tempEntry_pass (a : Nat) {rc : Int} (lo : Layout.rcStickyDrop < rc) (hi : rc < 0) :
    tempEntry a rc false = [] := by
  have hS : Layout.rcStickyDrop < 0 := by decide
  have hne : decRef rc ≠ some rc := by
    unfold decRef decRefCold
    by_cases h1 : rc = -1
    · subst h1; decide
    · have h2 : ¬ (1 < rc) := by omega
      have h3 : rc ≠ 0 := by omega
      have h4 : rc ≠ 1 := by omega
      have h5 : ¬ (0 ≤ rc ∨ rc ≤ Layout.rcStickyDrop) := by omega
      simp [h2, h3, h4, h5, h1]; omega
  simp [tempEntry, hne]

/-- The release steps keep every ledger entry that discounts no edge: a
check and a nonfinal landing keep the ledger, the final one appends its
skips. -/
theorem OwnRel.count_le_S {act : RelAct} (h : OwnRel A tid hf W act c p s s') (y : InFlight) :
    s.g.L.count y ≤ s'.g.L.count y := by
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ _ L => rw [L]; exact Nat.le_refl _
  | commit _ _ _ _ _ _ _ _ _ _ L => rw [L]; exact Nat.le_refl _
  | final _ _ _ _ _ _ _ L => rw [L, List.count_append]; omega

end Skips

/-! ## The labelled edges -/

section Label

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr}
  {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
  {ev : List TempEv}

/-- An atomic label's own step. -/
theorem AtomicTempLabel.seqOwn (h : AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' t t' ev) :
    GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () := by
  cases h with
  | incImm h => exact h
  | incCheck h => exact h
  | incLand h => exact h
  | incStale h => exact h
  | dec h => exact h
  | store h => exact h
  | retire h => exact h
  | dropStored h => exact h

/-- **A labelled own edge keeps the tracked argument multi-threaded**, at
any `Q₀` and `P`: its own step (`OwnStepS.mtBand_S`) or its release step
(`OwnRel.mtBand_S`). The tracked argument is not lent (`Q₀ a`). -/
theorem TempLabel.mtBand
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s) (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x)
    (ha : Q₀ a) (hb : s.g.MtBand a) : s'.g.MtBand a := by
  cases h with
  | atomic _ _ _ hat => exact hat.seqOwn.mtBand_S hd hQ₀ hM ha hb
  | own _ _ _ ho => exact ho.mtBand_S hd hQ₀ hM ha hb
  | writer _ _ _ ho => exact ho.mtBand_S hd hQ₀ hM ha hb
  | relCheck hr => exact hr.mtBand_S hd (hQ₀ a ha) hb
  | relLand _ _ _ _ _ hr =>
    rcases hr with hr | hr
    · exact hr.mtBand_S hd (hQ₀ a ha) hb
    · exact hr.mtBand_S hd (hQ₀ a ha) hb

/-- A skip entry discounts no edge and is no slot correction. -/
theorem skip_src {a : Nat} {y : InFlight} (hy : y = .skippedInc a ∨ y = .skippedDrop a) :
    y.src = none ∧ (∀ r b, y ≠ .edgeInc r b) ∧ (∀ b, y ≠ .incPending b) := by
  rcases hy with rfl | rfl <;> exact ⟨rfl, (fun _ _ e => by cases e), (fun _ e => by cases e)⟩

/-- **A labelled own edge records its events' skips in the ledger, the
ledger's skips kept**, at any `Q₀` and `P`, the writer arm's by the writer
family (`hw`). A release check's temporary drop records none: its test
passed (`tempEntry_pass`). -/
theorem TempLabel.skips
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s)
    (hw : WriterEdge tid W s s' → GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () →
      WrLab a W φ c p s s' φ' t t' ev → ∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
      s.g.L.count y + (tempEvSkips a ev).count y ≤ s'.g.L.count y) :
    ∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
      s.g.L.count y + (tempEvSkips a ev).count y ≤ s'.g.L.count y := by
  intro y hy
  obtain ⟨hsrc, he, hi⟩ := skip_src hy
  have nil : ∀ {cw : Nat → Prop} [DecidablePred cw], OwnStepS A Ψ Q₀ Q tid cw hf c p s s' →
      s.g.L.count y + (tempEvSkips a []).count y ≤ s'.g.L.count y := fun ho => by
    simpa [tempEvSkips] using ho.count_le_S hd hsrc he hi
  cases h with
  | atomic _ _ _ hat =>
    cases hat with
    | incImm ho hx hc hp hoa =>
      obtain ⟨-, hL⟩ := hx.incOne hc hp hoa
      rw [tempEvSkips_singleton, hL, List.count_append]
      exact Nat.add_le_add_left (tempEvEntry_ofInc_count_le a _ y) _
    | incCheck ho hx hrec =>
      rw [(hx.check_frame hrec).1]; simp [tempEvSkips]
    | incLand ho hl =>
      obtain ⟨-, -, -, -, -, -, -, -, hL, -⟩ := hl.facts
      rw [hL]; simp [tempEvSkips, tempEvEntry]
    | incStale ho hl =>
      obtain ⟨-, -, -, -, -, -, -, hL, -⟩ := hl.facts
      rw [hL, tempEvSkips_singleton, List.count_append]
      simp [tempEvEntry]
    | dec ho _ _ _ _ hL =>
      rw [hL, tempEvSkips_singleton, List.count_append]
      exact Nat.le_refl _
    | store ho => exact nil ho
    | retire ho => exact nil ho
    | dropStored ho _ _ _ _ _ _ _ _ _ hL =>
      obtain ⟨L₂, hL, hL₂⟩ := hL
      rw [hL, tempEvSkips_decLog, List.count_append]
      have := hL₂ y; omega
  | own _ _ _ ho => exact nil ho
  | writer _ _ hwe hs _ _ hwl => exact hw hwe hs hwl y hy
  | @relCheck _ _ _ _ _ _ _ _ b rcT tag hr _ _ _ _ _ _ _ htag hntag =>
    have hle := hr.count_le_S y
    cases tag with
    | true =>
      obtain ⟨hba, -, rfl⟩ := htag rfl
      rw [hba] at hr
      obtain ⟨o, -, rfl, lo, hi⟩ := hr.check_range
      rw [tempEvSkips_singleton]
      simp only [tempEvEntry, tempEntry_pass a lo hi, List.count_nil]
      omega
    | false =>
      obtain ⟨-, -, rfl⟩ := hntag rfl
      simpa [tempEvSkips] using hle
  | relLand _ _ _ _ _ hr =>
    rcases hr with hr | hr <;> simpa [tempEvSkips] using hr.count_le_S y

/-- **A labelled own edge's drops after a skip record their skips**: with
a skipped increment of `a` in the ledger and `a` multi-threaded, an atomic
drop finds `a`'s count in the never-freed band (`GState.LedgerWF.bound`),
and no release check of a temporary passes (`OwnRel.check_of_skip`); the
writer family's events are retains (`TempLabel.writer`). -/
theorem TempLabel.dropsSkip
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s) (hs : InFlight.skippedInc a ∈ s.g.L) (hb : s.g.MtBand a) :
    ∀ rc, TempEv.dec rc ∈ ev → InFlight.skippedDrop a ∈ tempEntry a rc false := by
  have band : ∀ o, s.g.V.heap a = some o → NeverFreedBand o.1.rc := fun o ho => by
    obtain ⟨o', ho', h1, h2⟩ := hb
    rw [ho] at ho'; cases ho'
    rcases hd.ledgerWF.bound a o ho (.inl hs) with h0 | h0
    · omega
    · have : (0 : Int) ≤ s.g.pendRel a := Int.natCast_nonneg _
      exact ⟨h1, by omega⟩
  intro rc hrc
  cases h with
  | atomic _ _ _ hat =>
    cases hat with
    | incImm => exact absurd (List.mem_singleton.mp hrc) (TempEv.ofInc_ne_dec _ _)
    | incCheck => cases hrc
    | incLand => cases List.mem_singleton.mp hrc
    | incStale => cases List.mem_singleton.mp hrc
    | dec _ _ _ hoa =>
      cases List.mem_singleton.mp hrc
      rw [tempEntry_band a (band _ hoa)]; exact List.mem_singleton_self _
    | store => cases hrc
    | retire => cases hrc
    | dropStored _ _ _ _ _ _ _ _ hoa =>
      have hb' := band _ hoa
      obtain ⟨e, he, he'⟩ := List.mem_map.mp hrc
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
      cases he'
      simp only [decN_band hb', Option.getD_some]
      rw [tempEntry_band a hb']; exact List.mem_singleton_self _
  | own => cases hrc
  | writer _ _ _ _ _ _ _ hk => cases hk _ hrc
  | @relCheck _ _ _ _ _ _ _ _ b rcT tag hr _ _ _ _ _ _ _ htag hntag =>
    cases tag with
    | true =>
      obtain ⟨hba, -, -⟩ := htag rfl
      rw [hba] at hr
      exact absurd hr (OwnRel.check_of_skip hd hs)
    | false =>
      obtain ⟨-, -, rfl⟩ := hntag rfl
      cases hrc
  | relLand => cases hrc

end Label

/-! ## The scalar fill -/

section ScalarFill

theorem count_mapIte_ne {α : Type} [DecidableEq α] (l : List α) {x y z : α} (hx : z ≠ x)
    (hy : z ≠ y) : (l.map fun e => if e = x then y else e).count z = l.count z := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : e = x
    · subst h; simp [Ne.symm hx, Ne.symm hy]
    · simp [h]

theorem count_mapIte_le {α : Type} [DecidableEq α] (l : List α) {x y z : α} (hx : z ≠ x) :
    l.count z ≤ (l.map fun e => if e = x then y else e).count z := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    simp only [List.map_cons, List.count_cons]
    by_cases h : e = x
    · subst h; simp only [↓reduceIte, beq_iff_eq]
      have : ¬ e = z := fun e' => hx e'.symm
      simp only [this, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; split <;> omega

theorem count_mapIte_self {α : Type} [DecidableEq α] (l : List α) {x y : α} (h : y ≠ x) :
    (l.map fun e => if e = x then y else e).count x = 0 :=
  List.count_eq_zero.mpr fun hm => by
    obtain ⟨b, -, e⟩ := List.mem_map.mp hm
    by_cases hb : b = x
    · simp only [hb, ↓reduceIte] at e; exact h e
    · simp only [hb, ↓reduceIte] at e

theorem EdgeWriter.stored_ne (w : EdgeWriter) (v : Nat) : w.stored v ≠ w := fun h => by
  have := congrArg EdgeWriter.cursor h
  simp [EdgeWriter.stored] at this

theorem EdgeWriter.stored_out_scalar {w : EdgeWriter} {v : Nat} (hv : IsScalar v) :
    (w.stored v).out = w.out := by
  simp [EdgeWriter.stored, EdgeWriter.owes, hv]

theorem EdgeWriter.parked_scalar {w : EdgeWriter} {v q : Nat} (hop : w.op = .fill v)
    (hv : IsScalar v) (hq : q ≠ w.dst) : w.parked q = 0 := by
  simp [EdgeWriter.parked, hop, hv, hq]

/-- The three operation shapes of a scalar fill's step (`ScalarFillLab`'s;
not trusted: a proof device): its start, a store, its finish. -/
def FillForm (W : List Nat) (w : EdgeWriter) (v : Nat) (g g' : GState) : Prop :=
  (w.cursor = 0 ∧ w.dst ∈ g.callW W g' ∧ g'.pend = .writer w :: g.pend) ∨
  (.writer w ∈ g.pend ∧ w.dst ∈ W ∧ w.cursor < w.size ∧
    g'.pend = g.pend.map fun op => if op = .writer w then .writer (w.stored v) else op) ∨
  (.writer w ∈ g.pend ∧ w.dst ∈ W ∧ w.cursor = w.size ∧ g'.pend = g.pend.erase (.writer w))

namespace FillForm

variable {W : List Nat} {w : EdgeWriter} {v : Nat} {g g' : GState}

/-- A fill's step changes no record but writers'. -/
theorem count_other (hF : FillForm W w v g g') :
    ∀ op, (∀ w', op ≠ .writer w') → g'.pend.count op = g.pend.count op := fun op hop => by
  rcases hF with ⟨-, -, hp⟩ | ⟨-, -, -, hp⟩ | ⟨-, -, -, hp⟩
  · rw [hp, List.count_cons]; simp [Ne.symm (hop w)]
  · rw [hp]; exact count_mapIte_ne _ (hop w) (hop _)
  · rw [hp, List.count_erase]; simp [Ne.symm (hop w)]

/-- A fill's step changes the operations in flight. -/
theorem pend_ne (hF : FillForm W w v g g') : g'.pend ≠ g.pend := fun e => by
  rcases hF with ⟨-, -, hp⟩ | ⟨hm, -, -, hp⟩ | ⟨hm, -, -, hp⟩
  · have := congrArg List.length (hp.symm.trans e); simp at this
  · have h0 := count_mapIte_self g.pend (x := .writer w) (y := .writer (w.stored v))
      (fun h => w.stored_ne v (PendingOp.writer.inj h))
    rw [← hp, e] at h0
    exact absurd (List.count_pos_iff.mpr hm) (by omega)
  · have := congrArg List.length (hp.symm.trans e)
    rw [List.length_erase_of_mem hm] at this
    have := List.length_pos_of_mem hm; omega

/-- A fill's step is no other writer's settlement of owed slots. -/
theorem ne_mapWriter (hF : FillForm W w v g g') (hout : w.out = []) {w' w'' : EdgeWriter} {P : List PendingOp}
    (hm : .writer w' ∈ g.pend) (hne : w'' ≠ w') (hw' : w'.out ≠ [])
    (hP : P = g.pend ∨ (∃ op, (∀ w₀, op ≠ .writer w₀) ∧ op ∈ g.pend ∧ P = g.pend.erase op)) :
    g'.pend ≠ mapWriter w' w'' P := fun e => by
  have hww : w' ≠ w := fun h => hw' (h ▸ hout)
  have hlen : (mapWriter w' w'' P).length = P.length := List.length_map ..
  rcases hP with rfl | ⟨op, hop, hopm, rfl⟩
  · rcases hF with ⟨-, -, hp⟩ | ⟨-, -, -, hp⟩ | ⟨hm', -, -, hp⟩
    · have := congrArg List.length (hp.symm.trans e); simp [hlen] at this
    · have h1 := count_mapIte_le g.pend (x := .writer w) (y := .writer (w.stored v))
        (z := .writer w') (fun h => hww (PendingOp.writer.inj h))
      have h0 : (mapWriter w' w'' g.pend).count (.writer w') = 0 :=
        count_mapIte_self g.pend (fun h => hne (PendingOp.writer.inj h))
      rw [← hp, e] at h1
      have := List.count_pos_iff.mpr hm; omega
    · have := congrArg List.length (hp.symm.trans e)
      rw [List.length_erase_of_mem hm', hlen] at this
      have := List.length_pos_of_mem hm'; omega
  · have h1 := hF.count_other op hop
    rw [e] at h1
    simp only [mapWriter] at h1
    rw [count_mapIte_ne _ (hop w') (hop w''), List.count_erase_self] at h1
    have := List.count_pos_iff.mpr hopm; omega

end FillForm

/-- **A scalar fill's step**, as an operation's step: it consumes and
produces nothing, keeps the ledger and the threads' references, and
changes no heap entry but its destination's (`PendStepX.start`, `store`,
`finish`; a store's word is the scalar, which owes nothing and moves no
reference in). -/
theorem PendStepX.fillForm {c p : Nat → Nat} {g g' : GState} {W : List Nat} {w : EdgeWriter}
    {v : Nat} (step : PendStepX A c p g g') (hF : FillForm W w v g g') (hop : w.op = .fill v)
    (hv : IsScalar v) :
    (∀ q, c q = 0) ∧ (∀ q, p q = 0) ∧ g'.L = g.L ∧ g'.held = g.held ∧
      (∀ q, q ≠ w.dst → g'.V.heap q = g.V.heap q) ∧
      ∀ y oy, g'.V.heap y = some oy → ∃ o, g.V.heap y = some o ∧ oy.2.refs = o.2.refs := by
  have hno := hF.count_other
  have same : ∀ {H H' : LeanHeap}, H' = H → ∀ y oy, H' y = some oy →
      ∃ o, H y = some o ∧ oy.2.refs = o.2.refs := fun e y oy hy => ⟨oy, e ▸ hy, rfl⟩
  cases step with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV hheld hL =>
    exact ⟨fun _ => rfl, fun _ => rfl, hL, hheld, fun _ _ => by rw [hV], same (by rw [hV])⟩
  | @store _ _ w₁ h cap xs a hmem _ hdst _ _ hfill _ _ hV hheld hL _ _ _ _ _ hpend =>
    have e : w₁ = w := by
      rcases hF with ⟨-, -, hp⟩ | ⟨-, -, -, hp⟩ | ⟨hm', -, -, hp⟩
      · have := congrArg List.length (hp.symm.trans hpend); simp at this
      · refine Classical.byContradiction fun hne => ?_
        have h1 := count_mapIte_le g.pend (x := .writer w) (y := .writer (w.stored v))
          (z := .writer w₁) (fun h => hne (PendingOp.writer.inj h))
        have h0 := count_mapIte_self g.pend (x := .writer w₁) (y := .writer (w₁.stored a))
          (fun h => w₁.stored_ne a (PendingOp.writer.inj h))
        rw [← hp, hpend] at h1
        have := List.count_pos_iff.mpr hmem; omega
      · have := congrArg List.length (hp.symm.trans hpend)
        rw [List.length_erase_of_mem hm', List.length_map] at this
        have := List.length_pos_of_mem hm'; omega
    subst e
    have ha := hfill v hop
    subst ha
    have hmv : w₁.movesIn a = false := by simp [EdgeWriter.movesIn, hop, hv]
    have how : w₁.owes a = false := by simp [EdgeWriter.owes, hv]
    refine ⟨fun q => by simp [hmv], fun _ => rfl, by rw [hL, how]; rfl,
      by rw [hheld]; funext q; simp [hmv], fun q hq => by rw [hV]; simp [LeanHeap.set, hq],
      fun y oy hy => ?_⟩
    rw [hV] at hy
    by_cases e : y = w₁.dst
    · subst e
      simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨_, hdst, by simp [ObjBody.refs, ObjBody.fields, List.filter_append, hv]⟩
    · simp only [LeanHeap.set, e, ↓reduceIte] at hy
      exact ⟨oy, hy, rfl⟩
  | finish _ _ _ _ _ hV _ hheld hL =>
    exact ⟨fun _ => rfl, fun _ => rfl, hL, hheld, fun _ _ => by rw [hV], same (by rw [hV])⟩
  | @begin _ _ a n l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @commit _ _ a n l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getOpen _ _ x v' _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @getInc _ _ x v' l hmem _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCheck _ _ x v' l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCommit _ _ x v' l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .checked l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getSkip _ _ x v' l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.refGet x v' .open l) fun _ e => by cases e
    rw [hp, count_mapIte_self _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getClose _ _ x v' _ _ l hmem _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ =>
    have := hno (.refGet x v' .incd l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @relCommit _ _ t a _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relAbort _ _ t a hmem _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @staleCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    have := hno (.staleCheck t a) fun _ e => by cases e
    rw [hp] at this; simp at this

/-- **A scalar fill's step, as the call's own step, is its writer arm**: a
legacy step keeps the operations in flight, a test pushes a check record,
a landing retires one, a stale skip keeps them, and a settlement or a
writer's landing changes another writer's record (one owing slots); the
fill's step does none of these (`FillForm`). So the call's references move
as the writer arm says. -/
theorem OwnStepS.mine_of_fillForm {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat}
    {hf c p : Nat → Nat} {W W₀ : List Nat} {s s' : RunState} {cw : Nat → Prop} [DecidablePred cw]
    {w : EdgeWriter} {v : Nat} (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s')
    (hd : DisciplineS Q P hf W₀ s) (hF : FillForm W w v s.g s'.g) (hout : w.out = []) :
    s'.mine = fun q => s.mine q + s.g.callPark cw q + p q - c q - s'.g.callPark cw q := by
  have hsame := hF.pend_ne
  have hoth := hF.count_other
  have leg : ∀ {u u' : RunState}, OwnStepM A Ψ Q₀ Q hf c p u u' → u.g.Inv →
      u.g.pend = s.g.pend → u'.g.pend = s'.g.pend → False := fun hm hi e e' =>
    hsame (by rw [← e', hm.pend_eq hi, e])
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact (leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle) hd.inv rfl rfl).elim
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact (leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend) hd.inv
        rfl rfl).elim
    · obtain ⟨x₀, o₀, hx₀, hx₀', hn⟩ : ∃ x o, s.g.V.heap x = none ∧ s'.g.V.heap x = some o ∧
          ¬ (ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o) :=
        Classical.byContradiction fun hc => hr fun x o hx hx' =>
          Classical.byContradiction fun hno => hc ⟨x, o, hx, hx', hno⟩
      obtain ⟨_, rd₀, -, -, -, hobj, hzp⟩ := (reads x₀ o₀ hx₀ hx₀').resolve_left hn
      obtain ⟨-, hstep⟩ := step.withRd hx₀ hx₀'
      have hm : OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := rd₀ } }
          { s' with g := { s'.g with rd := rd₀ } } :=
        .alloc (hstep rd₀) consumed mine
          (fun b hb hnm => ⟨(others b hb hnm).1, (others b hb hnm).2.1, fun _ _ _ => rfl⟩)
          mineTok hfTok
          (fun x o hx hx' => by
            have hx₁ : s.g.V.heap x = none := hx
            have hx₁' : s'.g.V.heap x = some o := hx'
            have e := step.new_unique hx₀ hx₀' hx₁ hx₁'
            subst e
            rw [hx₀'] at hx₁'; cases hx₁'
            exact ⟨hobj, hzp⟩)
          stQ marks idle pend
      exact (leg hm (hd.withRd rd₀).inv rfl rfl).elim
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact (leg (.update step own priv consumed mine mineTok hfTok idle keeps) hd.inv rfl rfl).elim
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact (leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend) hd.inv rfl rfl).elim
  | refx h => exact (leg (.refx h) hd.inv rfl rfl).elim
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact (leg (.walk step others calls one mine mineTok hfTok c0 p0) hd.inv rfl rfl).elim
  | @check b _ rec =>
    have := hoth (.staleCheck tid b) fun _ e => by cases e
    rw [rec] at this; simp at this
  | @land b n step =>
    have h1 := step.1
    obtain ⟨-, -, -, -, -, -, -, -, -, hp⟩ := step.facts
    have := hoth (.staleCheck tid b) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; omega
  | staleSkip step =>
    obtain ⟨-, -, -, -, -, -, -, -, hp⟩ := step.facts
    exact (hsame hp).elim
  | writer _ _ _ _ _ mine => exact mine
  | @writerSettle w' b k step =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hp⟩ := step.facts
    obtain ⟨⟨hm, hsel, -⟩, -⟩ := step
    refine (hF.ne_mapWriter hout hm (fun e => ?_) (fun e => ?_) (.inl rfl) hp).elim
    · have := congrArg (fun x : EdgeWriter => x.out.length) e
      simp only [List.length_drop] at this; have := hsel.1; have := hsel.2.1; omega
    · have h2 := hsel.2.1; rw [e] at h2; have := hsel.1; simp at h2; omega
  | @writerLand w' b k step =>
    have hmc := step.staleCheck_mem
    obtain ⟨-, -, -, -, -, -, -, -, -, hp⟩ := step.facts
    obtain ⟨⟨hm, hsel, -⟩, -⟩ := step
    refine (hF.ne_mapWriter hout hm (fun e => ?_) (fun e => ?_)
      (.inr ⟨_, (fun _ e => by cases e), hmc, rfl⟩) hp).elim
    · have := congrArg (fun x : EdgeWriter => x.out.length) e
      simp only [List.length_drop] at this; have := hsel.1; have := hsel.2.1; omega
    · have h2 := hsel.2.1; rw [e] at h2; have := hsel.1; simp at h2; omega
  | get g =>
    rename_i x w'
    rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, -, l, hm, e, -⟩
    · have := hoth (.refGet x w' .open l) fun _ e => by cases e
      rw [e, List.count_cons] at this; simp at this
    · have hne : PendingOp.refGet x w' b' l ≠ .refGet x w' b l := fun e' => by
        cases e'; rcases hadv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
      have := hoth (.refGet x w' b l) fun _ e => by cases e
      rw [e, count_mapIte_self _ hne] at this
      have := List.count_pos_iff.mpr hm; omega
    · have := hoth (.refGet x w' .incd l) fun _ e => by cases e
      rw [e, List.count_erase_self] at this
      have := List.count_pos_iff.mpr hm; omega

/-- **A holder stays one** across a step leaving its entry, the
references of every object, its counts and the ledger as they were
(`Holder.frame`, the bodies relaxed to their references). -/
theorem Holder.frameRefs {s s' : RunState} {q : Nat} (h : Holder s q)
    (hq : s'.g.V.heap q = s.g.V.heap q)
    (hb : ∀ y oy, s'.g.V.heap y = some oy → ∃ o, s.g.V.heap y = some o ∧ oy.2.refs = o.2.refs)
    (hh : s'.g.held q = s.g.held q) (hm : s'.mine q = s.mine q) (hL : s'.g.L = s.g.L) :
    Holder s' q := by
  obtain ⟨⟨⟨o, ho, hrc⟩, hm1, hh1, hU0, hU1, hU2⟩, hst⟩ := h
  refine ⟨⟨⟨o, by rw [hq]; exact ho, hrc⟩, by rw [hm]; exact hm1, by rw [hh]; exact hh1,
    by show s'.g.held q - single q q = 0; rw [hh]; exact hU0, fun x hx hxq => ?_,
    fun y oy hy => ?_⟩, fun y => by rw [hL]; exact hst y⟩
  · rw [hL] at hx; exact hU1 x hx hxq
  · obtain ⟨o', ho', he⟩ := hb y oy hy
    rw [he, hU2 y o' ho', hL]

theorem GState.mem_writers_iff {g : GState} {x : EdgeWriter} : x ∈ g.writers ↔ .writer x ∈ g.pend := by
  constructor
  · intro h
    obtain ⟨op, hop, e⟩ := List.mem_filterMap.1 h
    cases op <;> simp [PendingOp.writer?] at e
    subst e; exact hop
  · intro h; exact List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem mem_liveWriters {W : List Nat} {g : GState} {x : EdgeWriter} :
    x ∈ liveWriters W g ↔ x ∈ g.writers ∧ x.dst ∈ W := by
  simp [liveWriters, List.mem_filter]

theorem callPark_eq_sum (cw : Nat → Prop) [DecidablePred cw] (g : GState) (q : Nat) :
    g.callPark cw q = (g.writers.map fun x => if cw x.dst then x.parked q else 0).sum := by
  unfold GState.callPark
  induction g.writers with
  | nil => rfl
  | cons x l ih =>
    by_cases h : cw x.dst
    · simp [h, ih]
    · simp [h, ih]

/-- The writers after a scalar fill's step: the fill's record pushed,
advanced or erased. -/
theorem FillForm.writers {W : List Nat} {w : EdgeWriter} {v : Nat} {g g' : GState}
    (hF : FillForm W w v g g') :
    g'.writers = w :: g.writers ∨
      g'.writers = g.writers.map (fun x => if x = w then w.stored v else x) ∨
      (w ∈ g.writers ∧ g'.writers = g.writers.erase w) := by
  rcases hF with ⟨-, -, hp⟩ | ⟨-, -, -, hp⟩ | ⟨hm, -, -, hp⟩
  · left; unfold GState.writers; rw [hp]; simp [PendingOp.writer?]
  · right; left; unfold GState.writers; rw [hp, PendingOp.writers_map]
  · right; right
    exact ⟨GState.mem_writers_iff.mpr hm, by unfold GState.writers; rw [hp, PendingOp.writers_erase_writer]⟩

/-- **A scalar fill's step leaves every parked reference but its
destination's**: the fill's record parks only its destination. -/
theorem FillForm.callPark {W : List Nat} {w : EdgeWriter} {v : Nat} {g g' : GState}
    (hF : FillForm W w v g g') (hop : w.op = .fill v) (hv : IsScalar v) (cw : Nat → Prop)
    [DecidablePred cw] {q : Nat} (hq : q ≠ w.dst) : g'.callPark cw q = g.callPark cw q := by
  rw [callPark_eq_sum, callPark_eq_sum]
  have h0 : (if cw w.dst then w.parked q else 0) = 0 := by
    simp [EdgeWriter.parked_scalar hop hv hq]
  rcases hF.writers with e | e | ⟨hm, e⟩
  · rw [e, List.map_cons, List.sum_cons, h0, Nat.zero_add]
  · rw [e, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    by_cases hx : x = w
    · subst hx
      have hs : (x.stored v).parked q = 0 :=
        EdgeWriter.parked_scalar (w := x.stored v) hop hv hq
      simp only [Function.comp_apply, ↓reduceIte]
      show (if cw (x.stored v).dst then (x.stored v).parked q else 0) = _
      rw [show (x.stored v).dst = x.dst from rfl, hs, h0]; simp
    · simp [hx]
  · rw [e]
    have hp := ((List.perm_cons_erase hm).map fun x => if cw x.dst then x.parked q else 0).sum_nat
    rw [hp, List.map_cons, List.sum_cons, h0, Nat.zero_add]

/-- **The scalar inventory** (not trusted: a proof device): every live
writer of the call's is a scalar fill owing nothing; no parks, no funded
slots. -/
def scalarInv : WrInv Unit where
  valid W s _ := ∀ x ∈ liveWriters W s.g, (∃ v, x.op = .fill v ∧ IsScalar v) ∧ x.out = []
  parkAt _ _ := 0
  funded _ := []

theorem scalarInv_I {a : Nat} {W : List Nat} {s : RunState} {wr : Unit} :
    scalarInv.I a W s wr ↔ scalarInv.valid W s wr :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => Nat.zero_le _, List.nodup_nil, fun _ hk => by cases hk⟩⟩

theorem scalarInv_mass {W : List Nat} {s : RunState} {wr : Unit} : scalarInv.mass W s wr = 0 := by
  simp only [WrInv.mass, scalarInv, List.length_nil, Nat.add_zero]
  induction liveWriters W s.g with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- **The scalar fill meets the writer family's obligations**, at any
`Q₀`, `P` and operational phase: its inventory is the live writers'
being scalar fills owing nothing, kept by every edge that is not the
call's writer edge (their live writers unchanged, or only the other
threads'), and at its own edges (start, store, finish) its step consumes,
produces, parks and logs nothing at the tracked argument or a holder,
writing only its destination, whose references a scalar store leaves as
they were. -/
theorem scalarFill_ok {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
    {Φ : Type} {relOf : Φ → Option (Nat × Int × Bool)} :
    WrLabOK A Ψ Q₀ Q P tid hf a Φ Unit relOf (ScalarFillLab A) scalarInv () where
  init := fun _ => scalarInv_I.mpr fun x hx => by simp [liveWriters] at hx
  frameOwn := fun {W _ _ _ _ s s' t t' _} _ hI _ hl hnw => by
    have e : liveWriters (s.g.callW W s'.g) s'.g = liveWriters W s.g :=
      Classical.byContradiction fun h => hnw (.inl h)
    refine ⟨scalarInv_I.mpr fun x hx => ?_, by rw [scalarInv_mass, scalarInv_mass]⟩
    rw [e] at hx
    exact (scalarInv_I.mp hI) x hx
  frameEnv := fun {W _ _ s s' _} _ hI h => by
    refine ⟨scalarInv_I.mpr fun x hx => ?_, by rw [scalarInv_mass, scalarInv_mass]⟩
    obtain ⟨hx, hxW⟩ := mem_liveWriters.mp hx
    have hxW' : x.dst ∈ W := by
      simp only [GState.keepW, List.mem_filter, decide_eq_true_eq] at hxW; exact hxW.2
    have hc := h.callWriters x hxW'
    have hm : x ∈ s.g.writers := GState.mem_writers_iff.mpr (List.count_pos_iff.mp
      (hc ▸ List.count_pos_iff.mpr (GState.mem_writers_iff.mp hx)))
    exact (scalarInv_I.mp hI) x (mem_liveWriters.mpr ⟨hm, hxW'⟩)
  writer := fun {W φ φ' c p s s' t t' ev} hd _ hst _ ho _ hlab => by
    obtain ⟨rfl, rfl, hstep, w, v, hop, hv, hout, hda, hdS, hF⟩ := hlab
    have hF : FillForm W w v s.g s'.g := hF
    obtain ⟨hc0, hp0, hL, hheld, hheap, hrefs⟩ := hstep.fillForm hF hop hv
    obtain ⟨hI, hn, hnd, hS⟩ := hst
    have hmine := OwnStepS.mine_of_fillForm ho hd hF hout
    have hmq : ∀ q, q ≠ w.dst → s'.mine q = s.mine q := fun q hq => by
      rw [hmine]; dsimp only; rw [hF.callPark hop hv _ hq, hc0, hp0]; omega
    have hSq : ∀ q ∈ t'.S, q ≠ w.dst := fun q hq e => hdS (e ▸ hq)
    -- the new index's destinations: the old ones, or the fill's
    have hdsts : ∀ x ∈ s'.g.writers, x ∈ s.g.writers ∨ x = w ∨ x = w.stored v := fun x hx => by
      rcases hF.writers with e | e | ⟨-, e⟩
      · rw [e] at hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr (.inl rfl)
        · exact .inl hx
      · rw [e] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        by_cases h : y = w
        · simp [h]
        · simp [h, hy]
      · rw [e] at hx; exact .inl (List.mem_of_mem_erase hx)
    have hold : ∀ x ∈ s'.g.writers, x ∈ s.g.writers → x.dst ∈ s.g.callW W s'.g → x.dst ∈ W :=
      fun x _ hx hc => (GState.mem_callW_old (List.mem_map_of_mem hx)).mp (.inr hc)
    have hnew : ∀ d ∈ s.g.callW W s'.g, d ∈ W ∨ d = w.dst := fun d hd' => by
      simp only [GState.callW, List.mem_filter, List.mem_map, decide_eq_true_eq] at hd'
      obtain ⟨⟨x, hx, rfl⟩, h⟩ := hd'
      rcases h with h | h
      · exact .inl h
      · rcases hdsts x hx with hx' | rfl | rfl
        · exact absurd ⟨x, hx', rfl⟩ h
        · exact .inr rfl
        · exact .inr rfl
    refine ⟨⟨scalarInv_I.mpr fun x hx => ?_, by rw [hmq a (Ne.symm hda)]; exact hn, hnd,
      fun q hq => ?_⟩, fun q hq => ⟨hq, hheap q (hSq q hq)⟩, fun d hd' hd'' => absurd hd' hd'',
      ?_, fun y _ => by rw [hL]; simp [tempEvSkips], fun hm => by simp [tempEvSkips] at hm⟩
    · obtain ⟨hx, hxW⟩ := mem_liveWriters.mp hx
      rcases hdsts x hx with hx' | rfl | rfl
      · exact (scalarInv_I.mp hI) x (mem_liveWriters.mpr ⟨hx', hold x hx hx' hxW⟩)
      · exact ⟨⟨v, hop, hv⟩, hout⟩
      · exact ⟨⟨v, hop, hv⟩, by rw [EdgeWriter.stored_out_scalar hv, hout]⟩
    · obtain ⟨hH, hqa, hqW⟩ := hS q hq
      refine ⟨hH.frameRefs (hheap q (hSq q hq)) hrefs (by rw [hheld]) (hmq q (hSq q hq)) hL, hqa,
        fun hc => ?_⟩
      rcases hnew q hc with h | h
      · exact hqW h
      · exact hSq q hq h
    · simp only [WrInv.stock, scalarInv_mass, List.map_nil, tempExcess, List.count_nil]
      rw [edgesFrom_of_eq fun q hq => hheap q (hSq q hq)]
      push_cast; omega

end ScalarFill

/-! ## Writer edges and the own steps that are not -/

section WriterEdge

theorem count_writers (g : GState) (x : EdgeWriter) : g.writers.count x = g.pend.count (.writer x) := by
  unfold GState.writers
  induction g.pend with
  | nil => rfl
  | cons op l ih =>
    cases op <;> simp [List.filterMap_cons, PendingOp.writer?, List.count_cons, ih]

theorem count_liveWriters (W : List Nat) (g : GState) (x : EdgeWriter) :
    (liveWriters W g).count x = if x.dst ∈ W then g.pend.count (.writer x) else 0 := by
  unfold liveWriters
  by_cases h : x.dst ∈ W
  · rw [ite_eq_left h, List.count_filter (by simpa using h), count_writers]
  · rw [ite_eq_right h, List.count_eq_zero]
    intro hm; exact h (by simpa using (List.mem_filter.mp hm).2)

/-- **An own edge changing the record of a writer of the call's is a
writer edge**: the writer's destination in the old index or newly the
call's. -/
theorem WriterEdge.of_count {tid : Nat} {W : List Nat} {s s' : RunState} {w : EdgeWriter}
    (hw : w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g)
    (hc : s'.g.pend.count (.writer w) ≠ s.g.pend.count (.writer w)) : WriterEdge tid W s s' := by
  refine .inl fun e => ?_
  have h := congrArg (fun l => l.count w) e
  simp only [count_liveWriters] at h
  have hmem : ∀ {g : GState}, 0 < g.pend.count (.writer w) → w.dst ∈ g.writers.map (·.dst) :=
    fun hp => List.mem_map_of_mem (GState.mem_writers_iff.mpr (List.count_pos_iff.mp hp))
  by_cases hW : w.dst ∈ W
  · by_cases hC : w.dst ∈ s.g.callW W s'.g
    · simp only [hW, hC, ↓reduceIte] at h; exact hc h
    · simp only [hW, hC, ↓reduceIte] at h
      have h0 : s'.g.pend.count (.writer w) = 0 := Classical.byContradiction fun hn => hC (by
        simp only [GState.callW, List.mem_filter, decide_eq_true_eq]
        exact ⟨hmem (Nat.pos_of_ne_zero hn), .inl hW⟩)
      omega
  · have hC := hw.resolve_left hW
    simp only [hW, hC, ↓reduceIte] at h
    have h0 : s.g.pend.count (.writer w) = 0 := Classical.byContradiction fun hn => by
      simp only [GState.callW, List.mem_filter, decide_eq_true_eq] at hC
      exact hC.2.elim hW fun h' => h' (hmem (Nat.pos_of_ne_zero hn))
    omega

/-- An own edge keeping the writers and opening no check is no writer
edge. -/
theorem WriterEdge.not_of_writers {tid : Nat} {W : List Nat} {s s' : RunState}
    (hw : s'.g.writers = s.g.writers) (hc : ∀ b, s'.g.pend ≠ .staleCheck tid b :: s.g.pend) :
    ¬ WriterEdge tid W s s' := by
  rintro (h | ⟨-, b, hb⟩)
  · apply h
    have e : s.g.callW W s'.g = (s.g.writers.map (·.dst)).filter fun d => decide (d ∈ W) := by
      unfold GState.callW; rw [hw]
      exact List.filter_congr fun d hd => by simp [hd]
    unfold liveWriters
    rw [hw, e]
    exact List.filter_congr fun x hx => by
      simp [List.mem_filter, List.mem_map_of_mem hx]
  · exact hc b hb

variable {Ψ : RetPolicy} {Q₀ Q : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat} {W : List Nat}
  {s s' : RunState}

/-- **A writer step of the call's, its writer arms, is a writer edge**:
`OwnStepS.writer` changes the record of a writer of the call's (a start
pushes one, newly the call's), and a settlement or a writer's landing
spends owed slots of one, changing its record. -/
theorem OwnStepS.writer_writerEdge {step : PendStepX A c p s.g s'.g}
    (own : ∀ op, s'.g.pend.count op ≠ s.g.pend.count op →
      ∃ w, op = .writer w ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g)) :
    WriterEdge tid W s s' := by
  obtain ⟨op, hop⟩ : ∃ op, s'.g.pend.count op ≠ s.g.pend.count op :=
    Classical.byContradiction fun h => step.pend_ne fun op =>
      Classical.byContradiction fun hn => h ⟨op, hn⟩
  obtain ⟨w, rfl, hw⟩ := own _ hop
  exact WriterEdge.of_count hw hop

theorem WriterSettle.writerEdge {w : EdgeWriter} {b k : Nat} (step : WriterSettle A w b k s.g s'.g)
    (hw : w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g) : WriterEdge tid W s s' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hp⟩ := step.facts
  obtain ⟨⟨hm, hsel, -⟩, -⟩ := step
  refine WriterEdge.of_count hw fun e => ?_
  have hne : PendingOp.writer { w with out := w.out.drop k } ≠ .writer w := fun h => by
    have := congrArg (fun w : EdgeWriter => w.out.length) (PendingOp.writer.inj h)
    simp only [List.length_drop] at this; have := hsel.1; have := hsel.2.1; omega
  rw [hp] at e
  simp only [mapWriter] at e
  rw [count_mapIte_self _ hne] at e
  have := List.count_pos_iff.mpr hm; omega

theorem WriterLand.writerEdge {w : EdgeWriter} {b k : Nat} (step : WriterLand A tid w b k s.g s'.g)
    (hw : w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g) : WriterEdge tid W s s' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hp⟩ := step.facts
  obtain ⟨⟨hm, hsel, -⟩, -⟩ := step
  refine WriterEdge.of_count hw fun e => ?_
  have hne : PendingOp.writer { w with out := w.out.drop k } ≠ .writer w := fun h => by
    have := congrArg (fun w : EdgeWriter => w.out.length) (PendingOp.writer.inj h)
    simp only [List.length_drop] at this; have := hsel.1; have := hsel.2.1; omega
  rw [hp] at e
  simp only [mapWriter] at e
  rw [count_mapIte_self _ hne] at e
  have := List.count_pos_iff.mpr hm; omega

/-- **A holder kept by counts**: `Holder.frame` with each object's
references to the holder counted, not its body. -/
theorem Holder.frameCount {s s' : RunState} {q : Nat} (h : Holder s q)
    (hq : s'.g.V.heap q = s.g.V.heap q)
    (hb : ∀ y oy, s'.g.V.heap y = some oy → ∃ o, s.g.V.heap y = some o ∧
      oy.2.refs.count q = o.2.refs.count q)
    (hh : s'.g.held q = s.g.held q) (hm : s'.mine q = s.mine q)
    (hL : ∀ x, x.target = q ∨ x.src = some q → s'.g.L.count x = s.g.L.count x) : Holder s' q := by
  obtain ⟨⟨⟨o, ho, hrc⟩, hm1, hh1, hU0, hU1, hU2⟩, hst⟩ := h
  refine ⟨⟨⟨o, by rw [hq]; exact ho, hrc⟩, by rw [hm]; exact hm1, by rw [hh]; exact hh1,
    by show s'.g.held q - single q q = 0; rw [hh]; exact hU0, fun x hx hxq => ?_,
    fun y oy hy => ?_⟩, fun y => by rw [hL _ (.inr rfl)]; exact hst y⟩
  · have hc := hL x (.inl hxq)
    exact hU1 x (List.count_pos_iff.mp (hc ▸ List.count_pos_iff.mpr hx)) hxq
  · obtain ⟨o', ho', he⟩ := hb y oy hy
    rw [he, hU2 y o' ho', hL _ (.inl rfl)]

/-- **A get allocates nothing**: its open and close write an allocated
ref, its advance moves a count (`RCMove`). -/
theorem OwnGet.heap_none {Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} {hf c p : Nat → Nat}
    {s s' : RunState} {x w : Nat} (g : OwnGet A Q tid cw hf c p s s' x w) {q : Nat}
    (h0 : s.g.V.heap q = none) : s'.g.V.heap q = none := by
  obtain ⟨cg, pg, hps⟩ := g.step
  rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, -, l, hm, e, -⟩
  · obtain ⟨hh, size, hx, -, -, -, -, -, -, -, hV, -⟩ := hps.open_inv e
    have hqx : q ≠ x := fun e' => by subst e'; rw [hx] at h0; cases h0
    rw [hV]; simp [LeanHeap.set, hqx, h0]
  · exact (hps.adv_facts hm hadv e).2.1.1 q h0 id
  · obtain ⟨hh, size, hx, -, -, -, hV, -⟩ := hps.close_inv hm e
    have hqx : q ≠ x := fun e' => by subst e'; rw [hx] at h0; cases h0
    rw [hV]; simp [LeanHeap.set, hqx, h0]

/-- **A get keeps a holder of the call's it does not touch**: the word is
not the holder (at the open, the ref's slot names it with no `stale` entry,
which a holder's references forbid; at an advance, the record parks it
beside the call's reference, more than a holder's one; at the close, the
call would gain it), so its count, its references in the ledger and the
heap's references to it stay. -/
theorem OwnGet.keepHolder {Q : Nat → Prop} {tid : Nat} {cw : Nat → Prop} {hf c p : Nat → Nat}
    {s s' : RunState} {x w : Nat} (g : OwnGet A Q tid cw hf c p s s' x w)
    (hcom : ∀ q, s.mine q + hf q + s.g.markHeld q + s.g.pendHeld q + s.g.L.count (.incPending q) ≤
      s.g.held q) {q : Nat} (hx : Holder s q) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  obtain ⟨cg, pg, hps⟩ := g.step
  have hm' : s'.mine q = s.mine q := by rw [g.mine]; simp [hp]
  have hU2 := hx.1.2.2.2.2.2
  have hh1 := hx.1.2.2.1
  have hm1 := hx.1.2.1
  -- the ref's body, its slot `0` or a word other than the holder, counts it none
  have hslot : ∀ (size v : Nat), (IsScalar v ∨ v ≠ q) →
      (ObjBody.sealed .ref size [v]).refs.count q = 0 := fun size v hv => by
    rcases hv with hv | hv
    · simp [ObjBody.refs, hv]
    · apply List.count_eq_zero.mpr
      intro hm
      simp only [ObjBody.refs, List.mem_filter, List.mem_singleton] at hm
      exact hv hm.1.symm
  have hzero : ∀ size, (ObjBody.sealed .ref size [0]).refs.count q = 0 := fun size => by
    simp [ObjBody.refs]
  rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', hm, hadv, e, -⟩ | ⟨-, -, hpw, l, hm, e, -⟩
  · obtain ⟨hh, size, hxo, hw0, -, -, -, -, -, hstx, hV, hheld, hL, -⟩ := hps.open_inv e
    have hwq : IsScalar w ∨ w ≠ q := by
      by_cases hs : IsScalar w
      · exact .inl hs
      refine .inr fun e => ?_
      subst e
      have := hU2 x _ hxo
      rw [hstx] at this
      simp [ObjBody.refs, hs, hw0] at this
    refine hx.frameCount hH (fun y oy hy => ?_) ?_ hm' (fun z _ => by rw [hL])
    · by_cases hyx : y = x
      · subst hyx
        rw [hV] at hy; simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact ⟨_, hxo, by rw [hzero, hslot size w hwq]⟩
      · rw [hV] at hy; simp only [LeanHeap.set, hyx, ↓reduceIte] at hy
        exact ⟨oy, hy, rfl⟩
    · rw [hheld]
      rcases hwq with hs | hne
      · simp [hs]
      · simp [Ne.symm hne]
  · obtain ⟨-, hmv, -, hheld, -, hstale, -⟩ := hps.adv_facts hm hadv e
    have hwq : IsScalar w ∨ w ≠ q := by
      by_cases hs : IsScalar w
      · exact .inl hs
      refine .inr fun e => ?_
      subst e
      have h1 := PendingOp.parked_le_pendHeld hm w
      have h2 := hcom w
      have h3 : 1 ≤ (PendingOp.refGet x w b l).parked w := by
        simp only [PendingOp.parked, true_and, hs, not_false_eq_true, ↓reduceIte]
        split <;> omega
      omega
    refine hx.frameCount hH (fun y oy hy => ?_) ?_ hm' (fun z hz => ?_)
    · cases ho : s.g.V.heap y with
      | none => rw [hmv.1 y ho id] at hy; cases hy
      | some o => exact ⟨o, rfl, by rw [(hmv.2.2 y o oy ho hy).1]⟩
    · rw [hheld q]
      rcases hwq with hs | hne
      · simp [hs]
      · simp [Ne.symm hne]
    · rcases hz with ht | hsrc
      · exact (hps.adv_L hm hadv e).2 z (hwq.imp id fun hne => by rw [ht]; exact Ne.symm hne)
      · cases z with
        | stale a z' => cases hsrc; exact hstale q z'
        | _ => cases hsrc
  · obtain ⟨hh, size, hxo, -, -, -, hV, hheld, hL, -⟩ := hps.close_inv hm e
    have hwq : IsScalar w ∨ w ≠ q := by
      by_cases hs : IsScalar w
      · exact .inl hs
      refine .inr fun e => ?_
      subst e
      rw [hpw] at hp; simp [resultRefs, hs] at hp
    refine hx.frameCount hH (fun y oy hy => ?_) ?_ hm' (fun z _ => by rw [hL])
    · by_cases hyx : y = x
      · subst hyx
        rw [hV] at hy; simp only [LeanHeap.set, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact ⟨_, hxo, by rw [hzero, hslot size w hwq]⟩
      · rw [hV] at hy; simp only [LeanHeap.set, hyx, ↓reduceIte] at hy
        exact ⟨oy, hy, rfl⟩
    · rw [hheld]
      rcases hwq with hs | hne
      · simp [hs]
      · simp [Ne.symm hne]

/-! ### The call's own step attributing it no writer, its get included

The statements of `OwnStepS.nil_keepHolder`, `nil_newHolder` and
`nil_mtBand` as before the get arm (GETWIN-2): the forms attributing no
writer, and the get (`OwnStepS.nil_casesG`), which keeps a holder it does
not touch (`OwnGet.keepHolder`), allocates nothing (`OwnGet.heap_none`) and
keeps every multi-threaded count (`OwnGet.mtBand`). The forms with no window
of the call's open at either end: `OwnStepS.nil_keepHolderNoWin` and the
others. -/

section NoWriterGet

/-- **The call's own step attributing it no writer keeps a holder it does
not touch** (`OwnStep.keepHolder`; a passed test's record, a checked
landing or a stale skip at another object leaves it as it was; a get,
`OwnGet.keepHolder`). -/
theorem OwnStepS.nil_keepHolder (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hd : Discipline Q hf s) {q : Nat} (hx : Holder s q) (hc : c q = 0) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, hmine, -, -, rfl, rfl⟩ | ⟨b, n, hl, rfl, rfl, hmine⟩ |
      ⟨b, n, hl, rfl, rfl, hmine⟩ | ⟨_, _, g⟩
  rotate_left 4
  · exact g.keepHolder hd.committed hx hp hH
  · exact OwnStep.keepHolder hm (DisciplineP.withRd hd r) hx hc hp hH
  · exact hx.frame (by rw [hg]) (fun y oy hy => ⟨oy, by rw [hg] at hy; exact hy, rfl⟩) (by rw [hg])
      (by rw [hmine]) (fun x _ => by rw [hg])
  · obtain ⟨hoth, hself, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    have hqb : q ≠ b := by
      rintro rfl
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hx
      have := (hself o ho).2.1
      omega
    refine hx.frame (hoth q hqb) (fun y oy hy => ?_) ?_ ?_ (fun x _ => by rw [hL])
    · obtain ⟨o, ho, he, -⟩ := hl.heap_back hy
      exact ⟨o, ho, he⟩
    · rw [hheld]; simp [hqb]
    · rw [hmine]; simp [hqb]
  · obtain ⟨hheap, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    simp only at hp
    refine hx.frame (by rw [hheap]) (fun y oy hy => ⟨oy, by rw [hheap] at hy; exact hy, rfl⟩)
      (by rw [hheld]; simp only; rw [hp, Nat.add_zero]) (by rw [hmine]; simp only; rw [hp, Nat.add_zero])
      (fun x hx' => ?_)
    have h0 : (List.replicate n (InFlight.skippedInc b)).count x = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rw [List.eq_of_mem_replicate hm] at hx'
      by_cases hqb : q = b
      · subst hqb
        simp only [↓reduceIte] at hp
        subst hp
        simp at hm
      · rcases hx' with h1 | h1
        · exact hqb h1.symm
        · cases h1
    rw [hL, List.count_append, h0, Nat.add_zero]

/-- **The call's own step attributing it no writer: an object it
allocates whose one reference it holds is a holder of its**
(`OwnStep.newHolder`: no other form allocates, a get included,
`OwnGet.heap_none`). -/
theorem OwnStepS.nil_newHolder (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hd : Discipline Q hf s) {q : Nat} {o' : Obj} (hq0 : s.g.V.heap q = none)
    (hq1 : s'.g.V.heap q = some o') (hrc : o'.1.rc = 1) (hp : p q = 1) : Holder s' q := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ | ⟨_, _, g⟩
  rotate_left 4
  · rw [g.heap_none hq0] at hq1; cases hq1
  · exact OwnStep.newHolder hm (DisciplineP.withRd hd r) hq0 hq1 hrc hp
  · rw [hg] at hq1
    change s.g.V.heap q = some o' at hq1
    rw [hq0] at hq1; cases hq1
  · rw [(hl.none_iff' q).mpr hq0] at hq1; cases hq1
  · rw [hl.heap_eq, hq0] at hq1; cases hq1

/-- **The call's own step attributing it no writer keeps a protected count
multi-threaded** (`Rely` for a legacy step, `CheckedLand.mtBand`, the heap
kept by a test or a stale skip, a get by `OwnGet.mtBand`). -/
theorem OwnStepS.nil_mtBand (h : OwnStepS A Ψ Q Q tid (fun _ => False) hf c p s s')
    (hd : Discipline Q hf s) {a : Nat} (hQ : Q a) (hb : s.g.MtBand a) : s'.g.MtBand a := by
  rcases h.nil_casesG with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ | ⟨_, _, g⟩
  rotate_left 4
  · exact g.mtBand hb
  · obtain ⟨hr, hd', -⟩ := OwnStep.discipline hm (DisciplineP.withRd hd r)
    exact hb.rely hQ hr (hd'.present a hQ)
  · rw [hg]; exact hb
  · exact hl.mtBand hb
  · obtain ⟨o, ho, h1, h2⟩ := hb
    exact ⟨o, by rw [hl.heap_eq]; exact ho, h1, h2⟩

end NoWriterGet

/-- **An own step of the call's that is no writer edge is one of the
forms attributing it no writer** (`OwnStepS.nil_cases`' forms): a legacy
step at some bytes on both sides, a passed test's record opened, a
checked landing, a stale skip, or a get. Its writer arms are writer edges
(`OwnStepS.writer_writerEdge`, `WriterSettle.writerEdge`,
`WriterLand.writerEdge`). -/
theorem OwnStepS.cases_of_not_writerEdge
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hnw : ¬ WriterEdge tid W s s') :
    (∃ r r' : ByteReader, OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } }) ∨
      (∃ a, s'.g = { s.g with pend := .staleCheck tid a :: s.g.pend } ∧ s'.mine = s.mine ∧
        s'.mineTok = s.mineTok ∧ s'.hfTok = s.hfTok ∧ c = (fun _ => 0) ∧ p = (fun _ => 0)) ∨
      (∃ a n, CheckedLand A tid a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ a n, StaleSkip A a n s.g s'.g ∧ c = (fun _ => 0) ∧
        p = (fun q => if q = a then n else 0) ∧ s'.mine = (fun q => s.mine q + p q)) ∨
      (∃ x w, OwnGet A Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s' x w) := by
  have leg : OwnStepM A Ψ Q₀ Q hf c p s s' → ∃ r r' : ByteReader,
      OwnStepM A Ψ Q₀ Q hf c p { s with g := { s.g with rd := r } }
        { s' with g := { s'.g with rd := r' } } := fun hm => ⟨s.g.rd, s'.g.rd, hm⟩
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact .inl <| leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle)
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact .inl <| leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend)
    · obtain ⟨x₀, o₀, hx₀, hx₀', hn⟩ : ∃ x o, s.g.V.heap x = none ∧ s'.g.V.heap x = some o ∧
          ¬ (ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o) :=
        Classical.byContradiction fun hc => hr fun x o hx hx' =>
          Classical.byContradiction fun hno => hc ⟨x, o, hx, hx', hno⟩
      obtain ⟨_, rd₀, -, -, -, hobj, hzp⟩ := (reads x₀ o₀ hx₀ hx₀').resolve_left hn
      obtain ⟨-, hstep⟩ := step.withRd hx₀ hx₀'
      refine .inl ⟨rd₀, rd₀, .alloc (hstep rd₀) consumed mine
          (fun b hb hnm => ⟨(others b hb hnm).1, (others b hb hnm).2.1, fun _ _ _ => rfl⟩)
          mineTok hfTok
          (fun x o hx hx' => ?_) stQ marks idle pend⟩
      have hx₁ : s.g.V.heap x = none := hx
      have hx₁' : s'.g.V.heap x = some o := hx'
      have e := step.new_unique hx₀ hx₀' hx₁ hx₁'
      subst e
      rw [hx₀'] at hx₁'; cases hx₁'
      exact ⟨hobj, hzp⟩
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact .inl <| leg (.update step own priv consumed mine mineTok hfTok idle keeps)
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact .inl <| leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend)
  | refx h => exact .inl <| leg (.refx h)
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact .inl <| leg (.walk step others calls one mine mineTok hfTok c0 p0)
  | @check a step rec _ mine mineTok hfTok _ =>
    exact .inr (.inl ⟨a, (step.check_frame rec).1, mine, mineTok, hfTok, step.check_cp rec⟩)
  | @land a n step hc hp _ mine _ _ _ =>
    subst hc hp; exact .inr (.inr (.inl ⟨a, n, step, rfl, rfl, mine⟩))
  | @staleSkip a n step hc hp _ mine _ _ _ =>
    subst hc hp; exact .inr (.inr (.inr (.inl ⟨a, n, step, rfl, rfl, mine⟩)))
  | writer step own => exact absurd (OwnStepS.writer_writerEdge (step := step) own) hnw
  | writerSettle step own => exact absurd (step.writerEdge own) hnw
  | writerLand step own => exact absurd (step.writerEdge own) hnw
  | get g => exact .inr (.inr (.inr (.inr ⟨_, _, g⟩)))

end WriterEdge

/-! ## Holders kept by the own edges that are no writer edges -/

section Holders

variable {Ψ : RetPolicy} {Q₀ Q P P' : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}

/-- **`OwnStep.keepHolder` at any `Q₀` and `P`**, from `DisciplineB` on
both sides: the call's own step keeps a holder it does not touch. -/
theorem OwnStepM.keepHolderB (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hd : DisciplineB Q P hf s)
    (hd' : DisciplineB Q P' hf s') {q : Nat} (hx : Holder s q) (hc : c q = 0) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  have hSO : StaleOnly s.g.L q := hx.1.staleOnly
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · have he : EnvStep A [] Q₀ hf (fun _ => 0) (fun _ => 0) s.g s'.g := .walk hw.step
    obtain ⟨⟨⟨o, ho, hrc⟩, hm1, hh1, hun⟩, hst⟩ := hx
    have ho' : s'.g.V.heap q = some o := by rw [hH, ho]
    have hh' : s'.g.held q = 1 := by rw [hw.step.held]; exact hh1
    have hm' : s'.mine q = 1 := by rw [hw.mine]; exact hm1
    have hL : StaleOnly s'.g.L q := hd'.inv.1.staleOnly_of_one ho' hrc hh' fun x hx' hxq hs => by
      rcases he.newPos hd.deletions ho hrc hH (hw.step.noGain q) hun.2.2
          hd.pendingEdge.wf x hx' hxq hs with hx' | hw'
      · have := hSO x hx' hxq; rw [hs] at this; cases this
      · exact hw'
    refine ⟨hd'.inv.1.exclusive (fun y => by have := hd'.held_ge y; omega) (by omega) hL ho' hrc,
      fun y => ?_⟩
    rw [hw.step.stale_eq (by rw [ho']; rfl) y]; exact hst y
  obtain ⟨⟨⟨o, ho, hrc⟩, hm1, hh1, -⟩, hst⟩ := hx
  have ho' : s'.g.V.heap q = some o := by rw [hH, ho]
  have hh' : s'.g.held q = 1 := by rw [hF.held]; simp only [hc, hp]; omega
  have hm' : s'.mine q = 1 := by rw [hF.mine]; simp only [hc, hp]; omega
  have hL : StaleOnly s'.g.L q := hF.inv.1.staleOnly_of_one ho' hrc hh' fun x hx hxq hs => by
    rcases (hF.ledger fun _ => False).newPos hF.skips id ho' hrc x hx hxq hs with hx | hw
    · have := hSO x hx hxq; rw [hs] at this; cases this
    · exact hw
  refine ⟨hF.inv.1.exclusive (fun y => by have := hd'.held_ge y; omega) (by omega) hL ho' hrc,
    fun y => ?_⟩
  rw [(hF.ledger fun _ => False).stale (by rw [ho']; rfl) y]; exact hst y

/-- **`OwnStep.newHolder` at any `Q₀` and `P`**, from `DisciplineB` on
both sides. -/
theorem OwnStepM.newHolderB (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hd : DisciplineB Q P hf s)
    (hd' : DisciplineB Q P' hf s') {q : Nat} {o' : Obj} (hq0 : s.g.V.heap q = none)
    (hq1 : s'.g.V.heap q = some o') (hrc : o'.1.rc = 1) (hp : p q = 1) : Holder s' q := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · rw [hw.p0] at hp; cases hp
  have hU := hd.inv.1.unref (.inr hq0)
  have hc0 : c q = 0 := by
    have h1 := hF.consumed q; have h2 := hd.held_ge q; have h3 := hU.1; omega
  have hh' : s'.g.held q = 1 := by rw [hF.held]; simp only [hc0, hp]; have := hU.1; omega
  have hm' : s'.mine q = 1 := by
    rw [hF.mine]; simp only [hc0, hp]; have h2 := hd.held_ge q; have := hU.1; omega
  have hL : StaleOnly s'.g.L q := hF.inv.1.staleOnly_of_one hq1 hrc hh' fun x hx hxq hs => by
    rcases (hF.ledger fun _ => False).newPos hF.skips id hq1 hrc x hx hxq hs with hx | hw
    · have := hU.2.1 x hx hxq; rw [hs] at this; cases this
    · exact hw
  refine ⟨hF.inv.1.exclusive (fun y => by have := hd'.held_ge y; omega) (by omega) hL hq1 hrc,
    fun y => ?_⟩
  rw [(hF.ledger fun _ => False).stale (by rw [hq1]; rfl) y]
  exact hd.inv.1.stale_none hq0 y

end Holders

section NotWriter

variable {Ψ : RetPolicy} {Q₀ Q P P' : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat} {W W' : List Nat}
  {s s' : RunState}

/-- The call's references after its own step that is no writer edge:
moved by what it consumed and produced (`OwnStepS.nil_mine`). -/
theorem OwnStepS.notW_mine
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hnw : ¬ WriterEdge tid W s s') : s'.mine = fun q => s.mine q + p q - c q := by
  rcases h.cases_of_not_writerEdge hnw with ⟨r, r', hm⟩ | ⟨_, -, hm, -, -, rfl, rfl⟩ |
      ⟨_, _, -, rfl, -, hm⟩ | ⟨_, _, -, rfl, -, hm⟩ | ⟨_, _, g⟩
  · exact hm.mine_eq
  · rw [hm]; funext q; simp
  · rw [hm]; funext q; simp
  · rw [hm]; funext q; simp
  · rw [g.mine, g.hc]; funext q; simp

/-- What the call's own step that is no writer edge consumed it held
(`OwnStepS.nil_consumed`). -/
theorem OwnStepS.notW_consumed
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hnw : ¬ WriterEdge tid W s s') : ∀ q, c q ≤ s.mine q := by
  rcases h.cases_of_not_writerEdge hnw with ⟨r, r', hm⟩ | ⟨_, -, -, -, -, rfl, -⟩ |
      ⟨_, _, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, _, g⟩
  · exact hm.consumed
  · exact fun _ => Nat.zero_le _
  · exact fun _ => Nat.zero_le _
  · exact fun _ => Nat.zero_le _
  · rw [g.hc]; exact fun _ => Nat.zero_le _

/-- **The call's own step that is no writer edge keeps a holder it does
not touch** (`OwnStepS.nil_keepHolder` at any index, `Q₀` and `P`). -/
theorem OwnStepS.notW_keepHolder
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hnw : ¬ WriterEdge tid W s s') (hd : DisciplineS Q P hf W s) (hd' : DisciplineS Q P' hf W' s')
    {q : Nat} (hx : Holder s q) (hc : c q = 0) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  rcases h.cases_of_not_writerEdge hnw with ⟨r, r', hm⟩ | ⟨b, hg, hmine, -, -, rfl, rfl⟩ |
      ⟨b, n, hl, rfl, rfl, hmine⟩ | ⟨b, n, hl, rfl, rfl, hmine⟩ | ⟨_, _, g⟩
  rotate_left 4
  · exact g.keepHolder hd.committed hx hp hH
  · exact hm.keepHolderB (hd.withRd r).toB (hd'.withRd r').toB hx hc hp hH
  · exact hx.frame (by rw [hg]) (fun y oy hy => ⟨oy, by rw [hg] at hy; exact hy, rfl⟩) (by rw [hg])
      (by rw [hmine]) (fun x _ => by rw [hg])
  · obtain ⟨hoth, hself, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    have hqb : q ≠ b := by
      rintro rfl
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hx
      have := (hself o ho).2.1
      omega
    refine hx.frame (hoth q hqb) (fun y oy hy => ?_) ?_ ?_ (fun x _ => by rw [hL])
    · obtain ⟨o, ho, he, -⟩ := hl.heap_back hy
      exact ⟨o, ho, he⟩
    · rw [hheld]; simp [hqb]
    · rw [hmine]; simp [hqb]
  · obtain ⟨hheap, hheld, -, -, -, -, -, hL, -⟩ := hl.facts
    simp only at hp
    refine hx.frame (by rw [hheap]) (fun y oy hy => ⟨oy, by rw [hheap] at hy; exact hy, rfl⟩)
      (by rw [hheld]; simp only; rw [hp, Nat.add_zero]) (by rw [hmine]; simp only; rw [hp, Nat.add_zero])
      (fun x hx' => ?_)
    have h0 : (List.replicate n (InFlight.skippedInc b)).count x = 0 := by
      rw [List.count_eq_zero]
      intro hm
      rw [List.eq_of_mem_replicate hm] at hx'
      by_cases hqb : q = b
      · subst hqb
        simp only [↓reduceIte] at hp
        subst hp
        simp at hm
      · rcases hx' with h1 | h1
        · exact hqb h1.symm
        · cases h1
    rw [hL, List.count_append, h0, Nat.add_zero]

/-- **The call's own step that is no writer edge: an object it allocates
whose one reference it holds is a holder of its**
(`OwnStepS.nil_newHolder` at any index, `Q₀` and `P`). -/
theorem OwnStepS.notW_newHolder
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hnw : ¬ WriterEdge tid W s s') (hd : DisciplineS Q P hf W s) (hd' : DisciplineS Q P' hf W' s')
    {q : Nat} {o' : Obj} (hq0 : s.g.V.heap q = none)
    (hq1 : s'.g.V.heap q = some o') (hrc : o'.1.rc = 1) (hp : p q = 1) : Holder s' q := by
  rcases h.cases_of_not_writerEdge hnw with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ |
      ⟨_, _, g⟩
  rotate_left 4
  · rw [g.heap_none hq0] at hq1; cases hq1
  · exact hm.newHolderB (hd.withRd r).toB (hd'.withRd r').toB hq0 hq1 hrc hp
  · rw [hg] at hq1
    change s.g.V.heap q = some o' at hq1
    rw [hq0] at hq1; cases hq1
  · rw [(hl.none_iff' q).mpr hq0] at hq1; cases hq1
  · rw [hl.heap_eq, hq0] at hq1; cases hq1

/-- **The successor index of an own edge that is no writer edge**: a
destination in it is a live writer's of the call's before, at `W`. -/
theorem WriterEdge.mem_callW (hnw : ¬ WriterEdge tid W s s') {q : Nat}
    (hc : q ∈ s.g.callW W s'.g) : ∃ w ∈ s.g.writers, w.dst = q ∧ q ∈ W := by
  have e : liveWriters (s.g.callW W s'.g) s'.g = liveWriters W s.g :=
    Classical.byContradiction fun hn => hnw (.inl hn)
  have hc' := hc
  simp only [GState.callW, List.mem_filter, decide_eq_true_eq] at hc'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc'.1
  have : w ∈ liveWriters (s.g.callW W s'.g) s'.g := mem_liveWriters.mpr ⟨hw, hc⟩
  rw [e] at this
  exact ⟨w, (mem_liveWriters.mp this).1, rfl, (mem_liveWriters.mp this).2⟩

/-- **The successor index of an own edge that is no writer edge keeps the
outsiders out**: a destination off `W` is off it. -/
theorem WriterEdge.not_mem_callW (hnw : ¬ WriterEdge tid W s s') {q : Nat} (hq : q ∉ W) :
    q ∉ s.g.callW W s'.g := fun hc => by
  obtain ⟨_, _, _, h⟩ := WriterEdge.mem_callW hnw hc; exact hq h

/-- An object absent before an own edge that is no writer edge is off its
successor index: a live writer's destination is allocated. -/
theorem WriterEdge.not_mem_callW_of_none (hnw : ¬ WriterEdge tid W s s')
    (hd : DisciplineS Q P hf W s) {q : Nat} (hq : s.g.V.heap q = none) :
    q ∉ s.g.callW W s'.g := fun hc => by
  obtain ⟨w, hw, rfl, -⟩ := WriterEdge.mem_callW hnw hc
  obtain ⟨_, _, _, hb, -⟩ := (hd.pendingEdge.wf w hw).body
  rw [hq] at hb; cases hb

end NotWriter

/-! ## The release steps' frames -/

section RelFrame

variable {Ψ : RetPolicy} {Q₀ Q P P' : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat} {W W' : List Nat}
  {s s' : RunState}

/-- A release record erased: no check opened (the operations fewer). -/
theorem pend_ne_staleCheck_of_erase {P₁ P₂ : List PendingOp} {r : PendingOp} (h : P₂ = P₁.erase r)
    (b : Nat) : P₂ ≠ .staleCheck tid b :: P₁ := fun e => by
  have := congrArg List.length (h.symm.trans e)
  have := List.length_erase_le (l := P₁) (a := r)
  simp only [List.length_cons] at *; omega

/-- **The release check is no writer edge**: it opens a release record,
no check, and keeps the writers. -/
theorem OwnRel.check_notW {b : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check b rcT) c p s s') :
    ¬ WriterEdge tid W s s' := by
  rw [h.check_eq]
  refine WriterEdge.not_of_writers ?_ fun b' e => by cases List.cons.inj e |>.1
  unfold GState.writers; exact List.filterMap_cons_none rfl

/-- **The release check keeps a holder other than its target**,
unchanged: it parks the reference it releases, nothing else moves. -/
theorem OwnRel.check_keepHolder {b : Nat} {rcT : Int} (h : OwnRel A tid hf W (.check b rcT) c p s s')
    {q : Nat} (hx : Holder s q) (hqb : q ≠ b) : Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
  rw [h.check_eq]
  exact ⟨hx.frame rfl (fun y oy hy => ⟨oy, hy, rfl⟩) rfl (by simp [single_ne hqb]) fun _ _ => rfl, rfl⟩

/-- **The nonfinal landing is no writer edge**: it erases its record and
keeps the writers. -/
theorem OwnRel.commit_notW {b : Nat} (h : OwnRel A tid hf W (.commit b) c p s s') :
    ¬ WriterEdge tid W s s' := by
  cases h with
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    refine WriterEdge.not_of_writers ?_ (pend_ne_staleCheck_of_erase pend)
    unfold GState.writers; rw [pend]
    exact GState.writers_erase_release _ _ _

/-- **The nonfinal landing keeps a holder other than its target**,
unchanged: it moves the target's count and held references only. -/
theorem OwnRel.commit_keepHolder {b : Nat} (h : OwnRel A tid hf W (.commit b) c p s s') {q : Nat}
    (hx : Holder s q) (hqb : q ≠ b) : Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
  cases h with
  | commit _ _ _ obj _ _ _ _ update held L _ _ _ _ _ _ mine =>
    have hH : s'.g.V.heap q = s.g.V.heap q := by rw [update.heap_apply obj q]; simp [hqb]
    exact ⟨hx.frame hH (fun y oy hy => update.body_back hy) (by rw [held]; simp [single_ne hqb])
      (by rw [mine]) (fun _ _ => by rw [L]), hH⟩

/-- **The final landing is no writer edge**: it erases its record and
keeps the writers. -/
theorem OwnRel.final_notW {b : Nat} (h : OwnRel A tid hf W (.final b) c p s s') :
    ¬ WriterEdge tid W s s' := by
  cases h with
  | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend =>
    refine WriterEdge.not_of_writers ?_ (pend_ne_staleCheck_of_erase pend)
    unfold GState.writers; rw [pend]
    exact GState.writers_erase_release _ _ _

/-- **The final landing keeps a holder other than its target**,
unchanged: the drop touches the target's owning reach only, which is
shared (`DisciplineS.reach_shared`), a holder not; through the record's
reference returned (`DisciplineS.unpark`) it is the call's whole drop
(`OwnRel.final_ownStepS`), which keeps a holder it does not touch
(`OwnStepS.notW_keepHolder`). -/
theorem OwnRel.final_keepHolder {b : Nat} (h : OwnRel A tid hf W (.final b) c p s s')
    (hd : DisciplineS Q P hf W s) (hd' : DisciplineS Q P' hf W' s') {q : Nat} (hx : Holder s q)
    (hqb : q ≠ b) : Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
  have hrec := h.final_rec
  have hst := h.final_ownStepS (Ψ := []) (Q₀ := Q) hd
  have hcp : c = single b ∧ p = fun _ => 0 := by cases h; exact ⟨rfl, rfl⟩
  have hpend : s'.g.pend = s.g.pend.erase (.release tid b) := by
    cases h with
    | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact pend
  have hshared : ∃ o, s.g.V.heap b = some o ∧ isUnshared o.1.rc = false := by
    cases h with
    | final _ obj rc => exact ⟨_, obj, by rw [rc]; decide⟩
  have hH : s'.g.V.heap q = s.g.V.heap q := by
    cases h with
    | final _ obj rc pre cold =>
      have hroot : ∀ o', s.g.V.heap b = some o' → o'.1.rc = 1 ∨ o'.1.rc < 0 :=
        fun o' ho' => by rw [obj] at ho'; cases ho'; exact .inr (by omega)
      have hpa : 1 ≤ s.g.pendHeld b := by
        have := GState.pendHeld_erase_release hrec b; simp [single] at this; omega
      have hpubA : ∀ x, OwnedReach s.g.V.heap s.g.L (fun _ => True) (· = b) x → ¬ s.g.Marked x :=
        fun x hx => (hd.pendPublic x (hx.trans_roots fun r hr => .root (by subst hr; exact .inl hpa))).1
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨⟨o'', ho'', hs⟩, -⟩ := hd.reach_shared hshared pre.live.1 hpubA
        (DropTouches.ownedReach pre.2.2.2.1 (DropBy.touches (DecRefCold.toDecRef hroot cold) hne))
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hx
      rw [ho] at ho''; cases ho''
      rw [hrc] at hs; cases hs
  obtain ⟨rfl, rfl⟩ := hcp
  have hxu : Holder ⟨{ s.g with pend := s.g.pend.erase (.release tid b) }, fun q => s.mine q + single b q,
      s.mineTok, s.hfTok, s.callWin⟩ q :=
    hx.frame rfl (fun y oy hy => ⟨oy, hy, rfl⟩) rfl (by simp [single_ne hqb]) fun _ _ => rfl
  have hnw : ¬ WriterEdge tid W ⟨{ s.g with pend := s.g.pend.erase (.release tid b) },
      fun q => s.mine q + single b q, s.mineTok, s.hfTok, s.callWin⟩ s' := by
    refine WriterEdge.not_of_writers ?_ fun b' e => ?_
    · unfold GState.writers; rw [hpend]
    · rw [hpend] at e
      have := congrArg List.length e; simp at this
  exact ⟨hst.notW_keepHolder hnw (hd.unpark hrec hshared) hd' hxu (single_ne hqb) rfl hH, hH⟩

end RelFrame

/-! ## The accounting along a labelled own edge -/

section Stock

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr} {inv : WrInv Wr}
  {W W' : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
  {ev : List TempEv}

/-- The accounting valid and the stock moved by the events, from the
inventory framed (`hI`, `hm`) and the direct temporaries' and the holders'
part (`TempRunS.invW`'s). -/
theorem WrInv.stateOK_of
    (hI : inv.I a W' s' t'.wr) (hm : inv.mass W' s' t'.wr = inv.mass W s t.wr)
    (hn : t'.n ≤ s'.mine a) (hN : t'.S.Nodup) (hS : ∀ q ∈ t'.S, Holder s' q ∧ q ≠ a ∧ q ∉ W')
    (hE : ((t'.n + edgesFrom s'.g.V.heap t'.S a : Nat) : Int) =
      ((t.n + edgesFrom s.g.V.heap t.S a : Nat) : Int) + tempExcess (ev.map TempEv.kind)) :
    inv.StateOK a W' s' t' ∧
      (inv.stock a W' s' t' : Int) = inv.stock a W s t + tempExcess (ev.map TempEv.kind) := by
  refine ⟨⟨hI, hn, hN, hS⟩, ?_⟩
  unfold WrInv.stock
  rw [hm]
  push_cast at hE ⊢
  omega

/-- **A labelled own edge keeps the accounting valid and moves the stock
by its events**, at any `Q₀` and `P`, from the discipline on both sides:
the writer arm by the writer family (`WrLabOK.writer`); every other arm is
no writer edge (`TempLabel.atomic`, `own`; `OwnRel.check_notW`,
`commit_notW`, `final_notW`), its inventory framed (`WrLabOK.frameOwn`),
the direct temporaries and holders as `TempRunS.invW` has them
(`OwnStepS.notW_keepHolder`, `notW_newHolder`, `notW_mine`; the release
steps' `OwnRel.check_keepHolder`, `commit_keepHolder`,
`final_keepHolder`), the holders off the successor index
(`WriterEdge.not_mem_callW`). -/
theorem TempLabel.stateOK {wr₀ : Wr}
    (hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Wr relOf WrLab inv wr₀)
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s) (hd' : DisciplineS Q P hf (s.g.callW W s'.g) s')
    (hst : inv.StateOK a W s t) (hg : OwnGuards tid W s s') :
    inv.StateOK a (s.g.callW W s'.g) s' t' ∧
      (inv.stock a (s.g.callW W s'.g) s' t' : Int) =
        inv.stock a W s t + tempExcess (ev.map TempEv.kind) := by
  have frame := fun hnw : ¬ WriterEdge tid W s s' => hOK.frameOwn hd hst.1 hg h hnw
  have hst₀ := hst
  obtain ⟨-, hn, hN, hS⟩ := hst
  have hout : ∀ hnw : ¬ WriterEdge tid W s s', ∀ q ∈ t.S, q ∉ s.g.callW W s'.g :=
    fun hnw q hq => WriterEdge.not_mem_callW hnw (hS q hq).2.2
  cases h with
  | writer _ _ hwe hs _ _ hwl =>
    obtain ⟨h1, -, -, h4, -⟩ := hOK.writer hd hd' hst₀ hg hs hwe hwl
    exact ⟨h1, h4⟩
  | own _ _ hnw hs hca _ hfr =>
    obtain ⟨hI, hm⟩ := frame hnw
    refine WrInv.stateOK_of hI hm ?_ hN (fun q hq => ⟨hs.notW_keepHolder hnw hd hd' (hS q hq).1
      (hfr q hq).1 (hfr q hq).2.1 (hfr q hq).2.2, (hS q hq).2.1, hout hnw q hq⟩) ?_
    · rw [hs.notW_mine hnw]; dsimp only; omega
    · rw [edgesFrom_of_eq fun q hq => (hfr q hq).2.2]; simp [tempExcess]
  | @relCheck _ _ _ _ _ _ _ _ b rcT tag hr _ _ hbS _ _ hS' _ htag hntag =>
    have hnw := hr.check_notW
    obtain ⟨hI, hm⟩ := frame hnw
    have he := hr.check_eq
    have hmine : s'.mine a = s.mine a - single b a := by rw [he]
    have hV : s'.g.V.heap = s.g.V.heap := by rw [he]
    refine WrInv.stateOK_of hI hm ?_ (hS' ▸ hN) (fun q hq => ?_) ?_
    · cases tag with
      | true =>
        obtain ⟨rfl, h1, -⟩ := htag rfl
        rw [hmine, single_self]; omega
      | false =>
        obtain ⟨h1, h2, -⟩ := hntag rfl
        rw [hmine, h2]
        by_cases hba : b = a
        · subst hba; rw [single_self]; have := h1 rfl; omega
        · rw [single_ne (Ne.symm hba)]; omega
    · rw [hS'] at hq
      exact ⟨(hr.check_keepHolder (hS q hq).1 fun e => hbS (e ▸ hq)).1, (hS q hq).2.1, hout hnw q hq⟩
    · rw [hS', hV]
      cases tag with
      | true =>
        obtain ⟨-, h1, rfl⟩ := htag rfl
        simp [tempExcess, TempEv.kind]; omega
      | false =>
        obtain ⟨-, h2, rfl⟩ := hntag rfl
        simp [tempExcess, h2]
  | relLand _ _ _ hbS _ hr =>
    have key : ¬ WriterEdge tid W s s' ∧ s'.mine = s.mine ∧
        ∀ q ∈ t.S, Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
      rcases hr with hr | hr
      · refine ⟨hr.commit_notW, by cases hr with | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mine => exact mine,
          fun q hq => hr.commit_keepHolder (hS q hq).1 fun e => hbS (e ▸ hq)⟩
      · refine ⟨hr.final_notW, by cases hr with | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mine => exact mine,
          fun q hq => hr.final_keepHolder hd hd' (hS q hq).1 fun e => hbS (e ▸ hq)⟩
    obtain ⟨hnw, hmine, hkeep⟩ := key
    obtain ⟨hI, hm⟩ := frame hnw
    refine WrInv.stateOK_of hI hm (by rw [hmine]; exact hn) hN
      (fun q hq => ⟨(hkeep q hq).1, (hS q hq).2.1, hout hnw q hq⟩) ?_
    rw [edgesFrom_of_eq fun q hq => (hkeep q hq).2]; simp [tempExcess]
  | atomic _ _ hnw hat =>
    obtain ⟨hI, hm⟩ := frame hnw
    cases hat with
    | incImm hs hx hc hp ho =>
      obtain ⟨hH, -⟩ := hx.incOne hc hp ho
      have hkeep : ∀ q, q ≠ a → s'.g.V.heap q = s.g.V.heap q := fun q hq => by
        rw [hH]; simp [LeanHeap.setRc, hq]
      dsimp only at hn hN hS hout ⊢
      refine WrInv.stateOK_of hI hm ?_ hN (fun q hq => ⟨hs.notW_keepHolder hnw hd hd' (hS q hq).1
        (hc q) (by rw [hp, single_ne (hS q hq).2.1]) (hkeep q (hS q hq).2.1), (hS q hq).2.1,
        hout hnw q hq⟩) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, single_self]; omega
      · rw [edgesFrom_of_eq fun q hq => hkeep q (hS q hq).2.1]
        simp [tempExcess, TempEv.ofInc_kind] <;> omega
    | incCheck hs hx hrec =>
      have hgq := (hx.check_frame hrec).1
      obtain ⟨rfl, rfl⟩ := hx.check_cp hrec
      have hkeep : ∀ q, s'.g.V.heap q = s.g.V.heap q := fun q => by rw [hgq]
      dsimp only at hn hN hS hout ⊢
      refine WrInv.stateOK_of hI hm ?_ hN (fun q hq => ⟨hs.notW_keepHolder hnw hd hd' (hS q hq).1
        rfl rfl (hkeep q), (hS q hq).2.1, hout hnw q hq⟩) ?_
      · rw [hs.notW_mine hnw]; simpa using hn
      · rw [edgesFrom_of_eq fun q _ => hkeep q]; simp [tempExcess]
    | incLand hs hl hc hp =>
      obtain ⟨hoth, -⟩ := hl.facts
      dsimp only at hn hN hS hout ⊢
      refine WrInv.stateOK_of hI hm ?_ hN (fun q hq => ⟨hs.notW_keepHolder hnw hd hd' (hS q hq).1
        (hc q) (by rw [hp, single_ne (hS q hq).2.1]) (hoth q (hS q hq).2.1), (hS q hq).2.1,
        hout hnw q hq⟩) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, single_self]; omega
      · rw [edgesFrom_of_eq fun q hq => hoth q (hS q hq).2.1]
        simp [tempExcess, TempEv.kind] <;> omega
    | incStale hs hl hc hp =>
      obtain ⟨hheap, -⟩ := hl.facts
      dsimp only at hn hN hS hout ⊢
      refine WrInv.stateOK_of hI hm ?_ hN (fun q hq => ⟨hs.notW_keepHolder hnw hd hd' (hS q hq).1
        (hc q) (by rw [hp, single_ne (hS q hq).2.1]) (by rw [hheap]), (hS q hq).2.1,
        hout hnw q hq⟩) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, single_self]; omega
      · rw [edgesFrom_of_eq fun q _ => by rw [hheap]]
        simp [tempExcess, TempEv.kind] <;> omega
    | dec hs hc hp ho hH _ =>
      obtain ⟨rc', -, hH⟩ := hH
      have hkeep : ∀ q, q ≠ a → s'.g.V.heap q = s.g.V.heap q := fun q hq => by
        rw [hH]; simp [LeanHeap.setRc, hq]
      have h1 := hs.notW_consumed hnw a
      rw [hc, single_self] at h1
      dsimp only at hn hN hS hout ⊢
      refine WrInv.stateOK_of hI hm ?_ hN (fun q hq => ⟨hs.notW_keepHolder hnw hd hd' (hS q hq).1
        (by rw [hc, single_ne (hS q hq).2.1]) (hp q) (hkeep q (hS q hq).2.1), (hS q hq).2.1,
        hout hnw q hq⟩) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, single_self]; omega
      · rw [edgesFrom_of_eq fun q hq => hkeep q (hS q hq).2.1]
        simp [tempExcess, TempEv.kind] <;> omega
    | store hs hal hqa hq0 hq1 hk hk0 hfr =>
      rename_i n k q S wr o'
      obtain ⟨hrc, hc, hp, hoff, -⟩ := hal.adopt_new hq0 hq1
      dsimp only at hn hN hS hout ⊢
      have hqS : ∀ q' ∈ S, q' ≠ q := fun q' hq' e => by
        have := (hS q' hq').1.isSome; rw [e, hq0] at this; cases this
      refine WrInv.stateOK_of hI hm ?_ (List.nodup_cons.mpr ⟨fun h => hqS _ h rfl, hN⟩)
        (fun q' hq' => ?_) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, hk, single_ne (Ne.symm hqa)]; omega
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · exact ⟨hs.notW_newHolder hnw hd hd' hq0 hq1 hrc (by rw [hp, single_self]), hqa,
            WriterEdge.not_mem_callW_of_none hnw hd hq0⟩
        · exact ⟨hs.notW_keepHolder hnw hd hd' (hS q' hq').1 (hfr q' hq')
            (by rw [hp, single_ne (hqS q' hq')]) (hoff q' (hqS q' hq')), (hS q' hq').2.1,
            hout hnw q' hq'⟩
      · rw [edgesFrom_cons, hq1, edgesFrom_of_eq fun q' hq' => hoff q' (hqS q' hq')]
        simp only [Option.map_some, Option.getD_some, hk]
        simp [tempExcess]; omega
    | retire hs hqS hc ho hq0 hp hfr =>
      rename_i n q S wr o
      dsimp only at hn hN hS hout ⊢
      have hqa := (hS q hqS).2.1
      have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
        ((List.Nodup.mem_erase_iff hN).mp h').symm
      have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
        hfr q' (hmem q' h').1 (hmem q' h').2
      refine WrInv.stateOK_of hI hm ?_ (hN.erase _) (fun q' h' => ?_) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
      · obtain ⟨h1, h2⟩ := hmem q' h'
        refine ⟨hs.notW_keepHolder hnw hd hd' (hS q' h1).1 (by rw [hc, single_ne h2]) ?_ (hkeep q' h'),
          (hS q' h1).2.1, hout hnw q' h1⟩
        rw [hp]; exact (hS q' h1).1.refs_zero ho (hS q hqS).1.2
      · rw [edgesFrom_of_eq hkeep, edgesFrom_erase hqS ho]
        simp [tempExcess]; omega
    | dropStored hs hqS hc hp ho hq0 hpos hfr hoa hoa' hL =>
      rename_i n q S wr o oa
      dsimp only at hn hN hS hout ⊢
      have hqa := (hS q hqS).2.1
      have hmem : ∀ q', q' ∈ S.erase q → q' ∈ S ∧ q' ≠ q := fun q' h' =>
        ((List.Nodup.mem_erase_iff hN).mp h').symm
      have hkeep : ∀ q' ∈ S.erase q, s'.g.V.heap q' = s.g.V.heap q' := fun q' h' =>
        hfr q' (hmem q' h').1 (hmem q' h').2
      refine WrInv.stateOK_of hI hm ?_ (hN.erase _) (fun q' h' => ?_) ?_
      · rw [hs.notW_mine hnw]; simp only [hc, hp, single_ne (Ne.symm hqa)]; omega
      · obtain ⟨h1, h2⟩ := hmem q' h'
        exact ⟨hs.notW_keepHolder hnw hd hd' (hS q' h1).1 (by rw [hc, single_ne h2]) (hp q')
          (hkeep q' h'), (hS q' h1).2.1, hout hnw q' h1⟩
      · rw [edgesFrom_of_eq hkeep, edgesFrom_erase hqS ho, tempExcess_decEv]
        push_cast; omega

end Stock

/-! ## Holders kept by the other threads' edges -/

section EnvHolders

variable {Ψ : RetPolicy} {Q P P' : Nat → Prop} {tid : Nat} {hf c p : Nat → Nat} {W : List Nat}
  {s s' : RunState}

/-- **`OtherStep.keepHolder` at any `P`**, from `DisciplineB` on both
sides: another thread's step keeps the call's holders, unchanged. -/
theorem OtherStepP.keepHolderB (h : OtherStepP A Ψ Q P hf c p s s') (hd : DisciplineB Q P hf s)
    (hd' : DisciplineB Q P' hf s') {q : Nat} (hx : Holder s q) :
    Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
  have hG := hd.inv.1
  have hsh := hd.deletions
  have hex := hx.1
  obtain ⟨⟨o, ho, hrc⟩, hm1, hh1, -⟩ := hex
  have na := GlobalExclusive.not_accessible (hf := hf) hx.1
  have nd := GlobalExclusive.not_delAccess hx.1 hG
  have nr' : ¬ s.g.Reserved q ∨ s.g.CallReserved q := by
    by_cases hcr : s.g.CallReserved q
    · exact .inr hcr
    · exact .inl fun hr => (hd.reserved q hr).1 hcr (.root (.inl (by omega)))
  obtain ⟨hH, hst⟩ : s'.g.V.heap q = s.g.V.heap q ∧
      ∀ y, s'.g.L.count (.stale q y) = s.g.L.count (.stale q y) := by
    rcases nr' with nr | hcr
    · have he : s'.g.V.heap q = s.g.V.heap q := Classical.byContradiction fun hne => by
        rcases h.access_heap q hne with h0 | ha | ⟨-, ha⟩ | ⟨-, hr⟩ | ⟨hc, hp⟩ | ⟨-, op, hop, hne, hx⟩
        · rw [ho] at h0; cases h0
        · exact na ha.accessible
        · exact nd ha
        · exact nr hr
        · exact na (hp.trans_roots fun r hr => .root (.inl (by
            have := h.notCall r; have := hc.markHeld r; omega)))
        · exact na (hd.opAccessible hop hx (h.callLent_false hne))
      refine ⟨he, fun y => Classical.byContradiction fun e => ?_⟩
      have hb : (s'.g.V.heap q).isSome := by rw [he, ho]; rfl
      have := h.staleRule q y (fun hqD => nd (.root hqD)) hb e
      exact na (this.imp_left OtherAccessible.accessible).1
    · exact h.callFrameB hd hcr
  have ho' : s'.g.V.heap q = some o := by rw [hH, ho]
  have hng : s.g.NoGain s'.g q := fun y o' hy => Nat.le_of_not_lt fun hlt => by
    rcases h.stores y o' q hy hlt with h0 | ha | ⟨-, op, hop, hne, hpx⟩
    · rw [ho] at h0; cases h0
    · exact na ha.accessible
    · exact na (hd.opAccessible hop hpx (h.callLent_false hne))
  have hc : c q = 0 := by have := h.notCall q; omega
  have hp : p q = 0 := Classical.byContradiction fun hp => by
    rcases h.access_acquired q (by omega) with h0 | ha | ⟨-, ha⟩ | ⟨hwk, hr⟩ | ⟨hcl, hpr⟩ |
        ⟨-, op, hop, hne, hpx⟩
    · rw [ho] at h0; cases h0
    · exact na ha.accessible
    · exact nd ha
    · rcases nr' with nr | -
      · exact nr hr
      · have := congrFun (h.step.zero_of_marks hwk.marks_ne) q; exact hp this
    · exact na (hpr.trans_roots fun r hr => .root (.inl (by
        have := h.notCall r; have := hcl.markHeld r; omega)))
    · exact na (hd.opAccessible hop hpx (h.callLent_false hne))
  have hh' : s'.g.held q = 1 := by rw [h.step.held q]; omega
  have hm' : s'.mine q = 1 := by rw [h.mine_eq]; exact hm1
  have hSO : StaleOnly s.g.L q := hx.1.staleOnly
  have hL : StaleOnly s'.g.L q := hd'.inv.1.staleOnly_of_one ho' hrc hh' fun x hx' hxq hs => by
    rcases h.step.newPos hsh ho hrc hH hng hx.1.2.2.2.2.2 hd.pendingEdge.wf x hx' hxq hs with hx' | hw
    · have := hSO x hx' hxq; rw [hs] at this; cases this
    · exact hw
  exact ⟨⟨hd'.inv.1.exclusive (fun y => by have := hd'.held_ge y; omega) (by omega) hL ho' hrc,
    fun y => by rw [hst y]; exact hx.2 y⟩, hH⟩

/-- **Another thread's edge keeps the call's holders**, unchanged, at any
index and `P` (`OtherStepT.nil_frame`'s holders, over
`OtherStepT.legacy`'s forms, the discipline after each part by
`DisciplineS.otherStepP`). -/
theorem OtherStepT.keepHolderS (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s')
    (hd : DisciplineS Q P hf W s) {q : Nat} (hx : Holder s q) :
    Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b, he⟩ | ⟨t', w, b, k, -, hl⟩
  · exact hP.keepHolderB hd.toB (hd.otherStepP hP hkeep h.callWin h.callWinRec).2.1.toB hx
  · obtain ⟨⟨-, hd₂, -⟩, ⟨-, hd₃, -⟩⟩ := hd.legacy_split h hcw₂ hP₁ hP₂ he
    obtain ⟨h1, e1⟩ := hP₁.keepHolderB hd.toB hd₂.toB hx
    obtain ⟨h2, e2⟩ := hP₂.keepHolderB hd₂.toB hd₃.toB h1
    exact ⟨h2, e2.trans e1⟩
  · obtain ⟨hoth, hself, hheld, -⟩ := hl.facts
    have hqb : q ≠ b := by
      rintro rfl
      obtain ⟨⟨⟨o, ho, hrc⟩, -⟩, -⟩ := hx
      have := (hself o ho).2.1
      omega
    have e := hoth q hqb
    refine ⟨hx.frame e (fun y oy hy => ?_) (by rw [hheld]) (by rw [h.mine_eq])
      (fun x hx => hl.count_L ?_), e⟩
    · obtain ⟨o, ho, he, -⟩ := hl.heap_back hy
      exact ⟨o, ho, he⟩
    · rintro rfl
      rcases hx with hx | hx
      · exact hqb hx.symm
      · cases hx

end EnvHolders

section EnvStock

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr} {inv : WrInv Wr}
  {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {t : TempPh Wr}

/-- **Another thread's edge keeps the accounting valid and the stock**, at
any `Q₀`, `P` and index: the inventory framed (`WrLabOK.frameEnv`), the
call's references kept (`OtherStepT.mine_eq`), the holders kept unchanged
(`OtherStepT.keepHolderS`), the successor index within `W`. -/
theorem OtherStepT.stateOK {wr₀ : Wr}
    (hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Wr relOf WrLab inv wr₀)
    (h : OtherStepT A Ψ Q P tid (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    (hst : inv.StateOK a W s t) :
    inv.StateOK a (s'.g.keepW W) s' t ∧ inv.stock a (s'.g.keepW W) s' t = inv.stock a W s t := by
  obtain ⟨hI, hm⟩ := hOK.frameEnv hd hst.1 h
  obtain ⟨-, hn, hN, hS⟩ := hst
  have hkeep := fun q hq => h.keepHolderS hd (hS q hq).1
  refine ⟨⟨hI, by rw [h.mine_eq]; exact hn, hN, fun q hq => ⟨(hkeep q hq).1, (hS q hq).2.1, ?_⟩⟩, ?_⟩
  · simp only [GState.keepW, List.mem_filter, decide_eq_true_eq, not_and]
    exact fun _ => (hS q hq).2.2
  · unfold WrInv.stock
    rw [hm, edgesFrom_of_eq fun q hq => (hkeep q hq).2]

end EnvStock

/-! ## The release history at one edge, the writer arm discharged -/

section History

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {a : Nat}
  {Φ Wr : Type} {relOf : Φ → Option (Nat × Int × Bool)} {WrLab : WrLabel Φ Wr} {inv : WrInv Wr}
  {W : List Nat} {φ φ' : Φ} {c p : Nat → Nat} {s s' : RunState} {t t' : TempPh Wr}
  {ev : List TempEv}

/-- **`OwnStep.stQ` at any `Q₀`**: the call's legacy own step writes no
count of `Q₀` it finds single-threaded. -/
theorem OwnStepM.stQ {hf c p : Nat → Nat} (h : OwnStepM A Ψ Q₀ Q hf c p s s') :
    ∀ x o, Q₀ x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := by
  cases h with
  | prim _ hst => exact hst
  | alloc _ _ _ _ _ _ _ hst => exact hst
  | update hu => exact fun x _ hx _ _ => hu.heap_ne fun e => hu.notQ (e ▸ hx)
  | @thunk t _ _ _ _ _ _ notQ _ _ _ view =>
    intro x _ hx _ _
    have hne : x ≠ t := fun e => notQ (by rw [← e]; exact hx)
    rw [view]; simp [LeanHeap.set, hne]
  | @refx t _ _ hrefx =>
    obtain ⟨_, _, _, notQ, _, _, _, view, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _⟩ := hrefx
    intro x _ hx _ _
    have hne : x ≠ t := fun e => notQ (by rw [← e]; exact hx)
    rw [view]; simp [LeanHeap.set, hne]
  | walk hw =>
    intro x _ hx _ _
    obtain ⟨N, hW⟩ := hw.writes
    exact hW.heap_eq fun hxN => (hW.2.1 x hxN).1 hx

/-- **The call's own step that is no writer edge and no get writes no
count of `Q₀` it finds single-threaded** (`OwnStepS.nil_stQ` at any index
and `Q₀`). A get may: its increment of the word (`hng`). -/
theorem OwnStepS.notW_stQ {hf c p : Nat → Nat}
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hnw : ¬ WriterEdge tid W s s')
    (hng : ∀ x w, ¬ OwnGet A Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s' x w) :
    ∀ x o, Q₀ x → s.g.V.heap x = some o → 0 < o.1.rc → s'.g.V.heap x = s.g.V.heap x := by
  intro x o hx ho hpos
  rcases h.cases_of_not_writerEdge hnw with ⟨r, r', hm⟩ | ⟨b, hg, -⟩ | ⟨b, n, hl, -⟩ | ⟨b, n, hl, -⟩ |
      ⟨_, _, g⟩
  rotate_left 4
  · exact absurd g (hng _ _)
  · exact OwnStepM.stQ hm x o hx ho hpos
  · rw [hg]
  · obtain ⟨hoth, hself, -⟩ := hl.facts
    by_cases e : x = b
    · subst e; have := (hself o ho).2.1; omega
    · exact hoth x e
  · rw [hl.heap_eq]

/-- **A labelled own edge records its events' skips in the ledger, the
ledger's skips kept**, the writer arm by the writer family
(`WrLabOK.writer`), the others by `TempLabel.skips`. -/
theorem TempLabel.skipsOK {wr₀ : Wr}
    (hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Wr relOf WrLab inv wr₀)
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s) (hd' : DisciplineS Q P hf (s.g.callW W s'.g) s')
    (hst : inv.StateOK a W s t) (hg : OwnGuards tid W s s') :
    ∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
      s.g.L.count y + (tempEvSkips a ev).count y ≤ s'.g.L.count y :=
  h.skips hd fun hwe hs hwl => (hOK.writer hd hd' hst hg hs hwe hwl).2.2.2.2.1

/-- **A skipped increment on a labelled own edge leaves `a`
multi-threaded**: an atomic retain's skip finds the count frozen
(`incSkipped_frozen_of_nonpos`; at a positive count the step, no writer
edge, writes no count of `Q₀` it finds single-threaded,
`OwnStepS.notW_stQ`), and the increment keeps it so
(`mtMove_incRefN`); a stale skip's count is in the band
(`StaleSkip.band`); the writer arm's by the writer family
(`WrLabOK.writer`); no other arm logs a skipped increment. -/
theorem TempLabel.mtBand_skip {wr₀ : Wr}
    (hOK : WrLabOK A Ψ Q₀ Q P tid hf a Φ Wr relOf WrLab inv wr₀)
    (h : TempLabel A Ψ Q₀ Q tid hf a Φ Wr relOf WrLab W φ c p s s' φ' t t' ev)
    (hd : DisciplineS Q P hf W s) (hd' : DisciplineS Q P hf (s.g.callW W s'.g) s')
    (hst : inv.StateOK a W s t) (hg : OwnGuards tid W s s') (ha : Q₀ a) :
    InFlight.skippedInc a ∈ tempEvSkips a ev → s'.g.MtBand a := by
  intro hm
  cases h with
  | writer _ _ hwe hs _ _ hwl => exact (hOK.writer hd hd' hst hg hs hwe hwl).2.2.2.2.2 hm
  | own => simp [tempEvSkips] at hm
  | relLand => simp [tempEvSkips] at hm
  | @relCheck _ _ _ _ _ _ _ _ b rcT tag _ _ _ _ _ _ _ _ htag hntag =>
    cases tag with
    | true =>
      obtain ⟨-, -, rfl⟩ := htag rfl
      rw [tempEvSkips_singleton] at hm; exact absurd hm (skippedInc_not_mem_dec a _)
    | false =>
      obtain ⟨-, -, rfl⟩ := hntag rfl
      simp [tempEvSkips] at hm
  | atomic _ _ hnw hat =>
    cases hat with
    | incImm hs hx hc hp ho =>
      rename_i o
      obtain ⟨hH, -⟩ := hx.incOne hc hp ho
      have hsk : incSkipped o.1.rc 1 = 1 := incSkipped_of_mem_ofInc (by simpa [tempEvSkips] using hm)
      by_cases h0 : o.1.rc ≤ 0
      · obtain ⟨h1, h2⟩ := rcKind_frozen_iff.mp (incSkipped_frozen_of_nonpos h0 (by omega))
        have hneg : o.1.rc < 0 := by
          have : Layout.rcSticky < 0 := by decide
          omega
        obtain ⟨hn₁, hm₁, -⟩ := mtMove_incRefN o.1.rc 1 hneg
        refine ⟨({ o.1 with rc := incRefN o.1.rc 1 }, o.2), by rw [hH]; simp [LeanHeap.setRc, ho], ?_,
          hn₁⟩
        rcases hm₁ with hm₁ | hm₁
        · show Layout.rcStuckSt < incRefN o.1.rc 1
          rw [hm₁]; exact h1
        · exact hm₁
      · exfalso
        have e := hs.notW_stQ hnw (fun _ _ g => g.pend_ne hx.2.2.2.2.2.2.2.2) a o ha ho (by omega)
        rw [hH] at e
        simp only [LeanHeap.setRc, ↓reduceIte, ho, Option.map_some, Option.some.injEq] at e
        exact incRefN_one_ne_of_pos (by omega) (congrArg (fun o' : Obj => o'.1.rc) e)
    | incStale _ hl =>
      obtain ⟨o, ho, h1, h2⟩ := hl.band
      exact ⟨o, by rw [hl.heap_eq]; exact ho, h2, h1⟩
    | dec =>
      rw [tempEvSkips_singleton] at hm; exact absurd hm (skippedInc_not_mem_dec a _)
    | dropStored => exact absurd hm (skippedInc_not_mem_decEv a _ _)
    | incLand => simp [tempEvSkips, tempEvEntry] at hm
    | incCheck => simp [tempEvSkips] at hm
    | store => simp [tempEvSkips] at hm
    | retire => simp [tempEvSkips] at hm

end History

end LeanObjectModel
