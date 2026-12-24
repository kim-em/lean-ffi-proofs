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
    passed its test, so records no skip (`tempEntry_pass`).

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

/-- **The call's own step keeps a protected count multi-threaded**, at any
attribution of its writers: a legacy step by the discipline's count rely
(`DisciplineS.ownStepM`, `a` not lent), a checked landing by its guard
(`CheckedLand.mtBand`), a test, a stale skip or a writer's start, store or
finish by keeping every multi-threaded entry, a writer's settlement by
`WriterSettle.heap_fwd`. -/
theorem OwnStepS.mtBand_S {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ x, Q₀ x → Q x) (hM : ∀ x, Q x → ¬ Q₀ x → 0 < hf x) {a : Nat} (ha : Q₀ a)
    (hb : s.g.MtBand a) : s'.g.MtBand a := by
  have leg : ∀ {W' : List Nat} {u u' : RunState}, OwnStepM A Ψ Q₀ Q hf c p u u' →
      DisciplineS Q P hf W' u → u.g.MtBand a → u'.g.MtBand a := fun hm hdu hbu => by
    obtain ⟨-, hd', -, hc⟩ := hdu.ownStepM hm hQ₀ hM
    exact hbu.of_relyCount (fun o o' ho ho' hn =>
      (hc a o o' (hQ₀ a ha) ho ho' hn).resolve_right fun h => h.1 ha) (hd'.present a (hQ₀ a ha))
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact leg (.prim step.envPrim stQ consumed mine access mineTok hfTok idle) hd hb
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact leg (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend) hd hb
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
      have hb' := leg hm (hd.withRd rd₀) hb
      exact hb'
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact leg (.update step own priv consumed mine mineTok hfTok idle keeps) hd hb
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact leg (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok
      hfTok idle pend) hd hb
  | refx h => exact leg (.refx h) hd hb
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact leg (.walk step others calls one mine mineTok hfTok c0 p0) hd hb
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
  rcases h.legacy hwf with hP | ⟨s₂, hP₁, hP₂, t', b, he⟩ | ⟨t', w, b, k, -, hl⟩
  · obtain ⟨-, hd', hc⟩ := hd.otherStepP hP hkeep
    exact hb.of_relyCount (fun o o' ho ho' hn => hc a o o' ha ho ho' hn) (hd'.present a ha)
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he, List.count_erase]; simp
    obtain ⟨-, hd₂, hc₁⟩ := hd.otherStepP hP₁ fun w hw => by rw [← hc w]; exact hkeep w hw
    obtain ⟨-, hd', hc₂⟩ := hd₂.otherStepP hP₂ fun w _ => hc w
    exact (hb.of_relyCount (fun o o' ho ho' hn => hc₁ a o o' ha ho ho' hn) (hd₂.present a ha)).of_relyCount
      (fun o o' ho ho' hn => hc₂ a o o' ha ho ho' hn) (hd'.present a ha)
  · obtain ⟨-, s₁, hcl, htake⟩ := hl
    obtain ⟨o, ho, h1, h2⟩ := hcl.mtBand hb
    exact ⟨o, by rw [htake.1]; exact ho, h1, h2⟩

/-- **The call's release steps keep a protected count multi-threaded**: a
check keeps the view (`OwnRel.check_eq`); a nonfinal landing raises its
target's count from below `-1`, staying negative, and keeps the rest; the
final landing is, after the record's reference returns to the call, the
call's whole drop (`OwnRel.final_ownStepS`, `OwnStepS.mtBand_S`). -/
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
    have hrec := h.final_rec
    have hshared : ∃ o, s.g.V.heap b = some o ∧ isUnshared o.1.rc = false := by
      cases h with
      | final _ obj rc => exact ⟨_, obj, by rw [rc]; decide⟩
    have hd' := hd.unpark hrec hshared
    have hst := h.final_ownStepS (Ψ := []) (Q₀ := Q) hd
    exact hst.mtBand_S hd' (fun _ h => h) (fun _ hq hn => absurd hq hn) ha hb

end OwnBand

/-! ## Steps keeping the ledger's skips -/

section Skips

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat} {W : List Nat}
  {c p : Nat → Nat} {s s' : RunState}

/-- The call's legacy step keeps every ledger entry that discounts no
edge (`OwnStep.count_le`, at any `Q₀`). -/
theorem OwnStepM.count_le_S (h : OwnStepM A Ψ Q₀ Q hf c p s s') (hinv : s.g.Inv) {y : InFlight}
    (hy : y.src = none) : s.g.L.count y ≤ s'.g.L.count y := by
  rcases h.facts_or hinv with hF | hw
  · exact (hF.ledger fun _ => False).count_le hy
  · obtain ⟨N, hW⟩ := hw.step.writes
    exact hW.ledger.1.count_le hy

/-- **The call's own step keeps every ledger entry that discounts no edge
and is no slot correction**, at any attribution of its writers: a
settlement erases slot corrections and appends skipped increments, a
landing erases slot corrections, a store may append one. -/
theorem OwnStepS.count_le_S {cw : Nat → Prop} [DecidablePred cw]
    (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s') (hd : DisciplineS Q P hf W s) {y : InFlight}
    (hy : y.src = none) (he : ∀ r b, y ≠ .edgeInc r b) : s.g.L.count y ≤ s'.g.L.count y := by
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
  rcases h.legacy hwf with hP | ⟨s₂, hP₁, hP₂, t', b, he'⟩ | ⟨t', w, b, k, -, hl⟩
  · exact hP.count_le_S hd.deletions hy he hi
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he', List.count_erase]; simp
    obtain ⟨-, hd₂, -⟩ := hd.otherStepP hP₁ fun w hw => by rw [← hc w]; exact hkeep w hw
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
    (hw : WrLab a W φ c p s s' φ' t t' ev → ∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
      s.g.L.count y + (tempEvSkips a ev).count y ≤ s'.g.L.count y) :
    ∀ y, y = .skippedInc a ∨ y = .skippedDrop a →
      s.g.L.count y + (tempEvSkips a ev).count y ≤ s'.g.L.count y := by
  intro y hy
  obtain ⟨hsrc, he, -⟩ := skip_src hy
  have nil : ∀ {cw : Nat → Prop} [DecidablePred cw], OwnStepS A Ψ Q₀ Q tid cw hf c p s s' →
      s.g.L.count y + (tempEvSkips a []).count y ≤ s'.g.L.count y := fun ho => by
    simpa [tempEvSkips] using ho.count_le_S hd hsrc he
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
  | writer _ _ _ _ _ _ hwl => exact hw hwl y hy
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

end LeanObjectModel
