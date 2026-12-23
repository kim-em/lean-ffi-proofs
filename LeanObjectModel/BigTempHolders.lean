/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.BigTemp
public import LeanObjectModel.RelyAccess

/-!
# The call's holders of stored temporaries (milestone 5)

An object the call holds exclusively (`GlobalExclusive` for the call's
own references) in which it stores temporary references to an argument:
the steps that keep it so.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat}

theorem ledgerAt_nonneg {L : List InFlight} {a : Nat} (h : ∀ y ∈ L, y.target = a → 0 < y.weight) :
    0 ≤ ledgerAt L a := by
  induction L with
  | nil => exact Int.le_refl _
  | cons x L ih =>
    rw [ledgerAt_cons]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    split
    · have := h x (List.mem_cons_self ..) (by assumption); omega
    · omega

theorem ledgerAt_pos {L : List InFlight} {a : Nat} (h : ∀ y ∈ L, y.target = a → 0 < y.weight)
    {x : InFlight} (hx : x ∈ L) (hxa : x.target = a) : 1 ≤ ledgerAt L a := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    rw [ledgerAt_cons]
    have h0 := ledgerAt_nonneg (L := L) (a := a) fun z hz => h z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)]; have := h x (List.mem_cons_self ..) hxa; omega
    · have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hx
      split
      · have := h y (List.mem_cons_self ..) (by assumption); omega
      · omega

theorem ledgerAt_split (L : List InFlight) (a : Nat) :
    ledgerAt L a = ledgerAt (L.filter fun x => x.src.isSome) a +
      ledgerAt (L.filter fun x => !x.src.isSome) a := by
  rw [← ledgerAt_append]
  exact ledgerAt_perm (List.filter_append_perm _ L).symm a

/-- **An object at the single-threaded count 1, held once, whose only
non-`stale` entries are positive corrections, has only `stale` entries**:
its count balances its one reference, so its owning edges and the
corrections cancel, each non-negative. -/
theorem GlobalCount.staleOnly_of_one {H : LeanHeap} {held : Nat → Nat} {L : List InFlight} {D : List Nat}
    (hG : GlobalCount H held L D) {q : Nat} {o : Obj} (ho : H q = some o) (hrc : o.1.rc = 1)
    (hh : held q = 1) (hpos : ∀ x ∈ L, x.target = q → x.src = none → 0 < x.weight) :
    StaleOnly L q := by
  intro x hx hxq
  cases hs : x.src with
  | some _ => rfl
  | none =>
    exfalso
    have hqD := (hG.held_live (show 1 ≤ held q by omega)).1
    have hst := hG.stale_le
    obtain ⟨S, hS, hc, -⟩ := hG
    have hcount := hc q o 1 ho hqD (by rw [hrc]; decide)
    rw [hh, ledgerAt_split] at hcount
    have hn : 1 ≤ ledgerAt (L.filter fun x => !x.src.isSome) q :=
      ledgerAt_pos (fun y hy hyq => hpos y (List.mem_filter.mp hy).1 hyq (by
        have := (List.mem_filter.mp hy).2; cases e : y.src <;> simp_all))
        (List.mem_filter.mpr ⟨hx, by simp [hs]⟩) hxq
    have hL' : ∀ y ∈ L.filter (fun x => x.src.isSome), y.target = q → ∃ c ∈ S, y = .stale c q :=
      fun y hy hyq => by
        obtain ⟨hy, hys⟩ := List.mem_filter.mp hy
        obtain ⟨c, rfl⟩ := InFlight.eq_stale hyq (by simpa using hys)
        exact ⟨c, stale_mem_support hS (fun src => hst src q) hy, rfl⟩
    have hl := ledgerAt_stale hS.1 hL'
    have hcnt : ∀ c, (L.filter fun x => x.src.isSome).count (.stale c q) = L.count (.stale c q) :=
      fun c => List.count_filter (by simp [InFlight.src])
    simp only [hcnt] at hl
    have hle := sum_map_le (S := S) (f := fun c => L.count (.stale c q))
      (g := fun b => ((H b).map fun o => o.2.refs.count q).getD 0) (fun b _ => hst b q)
    have he : edgesFrom H S q = (S.map fun b => ((H b).map fun o => o.2.refs.count q).getD 0).sum :=
      rfl
    omega

/-- A step's new entries about an object at the count 1 that are not
`stale` are positive corrections: no skipped increment (the count is
tracked, `SkipsUntracked`) and no reset (not asked of it, `R`). -/
theorem LedgerStep.newPos {R : Nat → Prop} {L L' : List InFlight} {H' : LeanHeap}
    (hL : LedgerStep R L L' H') (hsk : SkipsUntracked L L' H') {q : Nat} (hR : ¬ R q) {o : Obj}
    (ho : H' q = some o) (hrc : o.1.rc = 1) :
    ∀ x ∈ L', x.target = q → x.src = none → x ∈ L ∨ 0 < x.weight := by
  intro x hx hxq _
  rcases hL with ⟨L₂, rfl, h₂⟩ | ⟨b, rfl, -⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · rcases h₂ x hx with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl, hc⟩
      · exact .inr (show (0 : Int) < 1 by decide)
      · cases hxq
        have hlt : L.count (.skippedInc c) < (L ++ L₂).count (.skippedInc c) := by
          rw [List.count_append]; have := List.count_pos_iff.mpr hx; omega
        have := hsk c o hlt ho
        have : Layout.rcSticky < 0 := by decide
        omega
      · cases hxq; exact absurd hc hR
  · exact .inl (List.mem_filter.mp hx).1

/-- Another thread's step adds, about an object at the count 1 it leaves
unchanged, no non-`stale` entry but positive corrections (a marking's
steps, `EnvStepP.mark` and `EnvStepP.walk`, write a count they mark, so
such an object is not among them). An edge writer's step, for an
object to which no object has an edge but `stale` ones (`hu`) and none
gains one (`hng`), adds none either: a store would add the edge, and a
resolution's target is an outstanding slot's, an edge from a destination
with no `stale` slot (`EdgeWriter.WF`, `hwf`). -/
theorem EnvStepP.newPos {P : Nat → Prop} {c p : Nat → Nat} {s s' : GState} (h : EnvStepP A Ψ Q P hf c p s s')
    (hsh : s.DelShape) {q : Nat} {o : Obj} (ho : s.V.heap q = some o) (hrc : o.1.rc = 1)
    (hH : s'.V.heap q = s.V.heap q) (hng : s.NoGain s' q)
    (hu : ∀ y oy, s.V.heap y = some oy → oy.2.refs.count q = s.L.count (.stale y q))
    (hwf : ∀ w ∈ s.writers, w.WF s) :
    ∀ x ∈ s'.L, x.target = q → x.src = none → x ∈ s.L ∨ 0 < x.weight := by
  have ho' : s'.V.heap q = some o := by rw [hH, ho]
  cases h with
  | pending hp =>
    cases hp with
    | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | finish _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | @store _ _ w hd cap xs a _ _ _ _ _ _ _ _ hV _ hL =>
      intro x hx hxq _
      rw [hL] at hx
      split at hx
      · next hown =>
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl hx
        · rw [List.mem_singleton] at hx; subst hx
          simp only [InFlight.target] at hxq; subst hxq
          have hs := ((EdgeWriter.owes_iff w a).1 hown).1
          have := hng w.dst (hd, .array cap (xs ++ [a])) (by rw [hV]; simp [LeanHeap.set])
          rw [‹s.V.heap w.dst = _›] at this
          simp only [Option.map_some, Option.getD_some, array_refs_append] at this
          simp [hs] at this
          omega
      · exact .inl hx
    | @resolve _ _ w a o₁ L₀ _ _ _ hmem hne hall _ _ ho₁ hr₁ _ _ _ hi hperm hL =>
      intro x hx hxq _
      obtain ⟨_, -, -, -, -, -, -, -, -, ⟨m, hm⟩, -⟩ := resolve_upd ho₁ hr₁ hi hperm hL
      rcases List.mem_append.mp (hm.mem_iff.1 hx) with hx | hx
      · exact .inl ((hperm.mem_iff).2 (List.mem_append_left _ hx))
      · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hx
        simp only [InFlight.target] at hxq; subst hxq
        obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
        have hwm : w ∈ s.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
        have hwf' := hwf w hwm
        obtain ⟨hd, cap, xs, hb, hlen, -⟩ := hwf'.body
        obtain ⟨hkc, hns⟩ := hwf'.out k hk
        have hsw : s.slotWord w.dst k = xs.getD k 0 := by simp [GState.slotWord, hb, ObjBody.elems]
        have hxs : xs.getD k 0 ∈ xs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _
        rw [hsw] at hns
        have h1 := array_refs_count_pos (cap := cap) hxs hns
        rw [← hsw, hall k hk] at h1
        have := hu _ _ hb; simp only at this
        rw [this, hwf'.noStale] at h1; omega
    | @begin _ _ a n l o₁ _ _ _ _ ho₁ _ hun _ _ _ hL =>
      intro x hx hxq _
      rw [hL] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hx
        simp only [InFlight.target] at hxq; subst hxq
        rw [ho] at ho₁; cases ho₁
        have := hun.2; omega
    | commit _ _ _ _ _ _ _ _ hperm hL =>
      intro x hx _ _
      rw [hL] at hx
      exact .inl ((hperm.mem_iff).2 (List.mem_append_left _ hx))
    | getOpen _ _ _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | @getCheck _ _ _ w _ o₁ _ _ _ ho₁ _ _ hneg _ _ _ hL =>
      intro x hx hxq _
      rw [hL] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · -- a check of a count at 1 is none: it is multi-threaded
        rw [List.mem_singleton] at hx; subst hx
        simp only [InFlight.target] at hxq; subst hxq
        rw [ho] at ho₁; cases ho₁; omega
    | getCommit _ _ _ _ _ _ _ _ _ hperm hL =>
      intro x hx _ _
      rw [hL] at hx
      exact .inl ((hperm.mem_iff).2 (List.mem_append_left _ hx))
    | @getSkip _ _ _ w _ o₁ _ _ _ ho₁ hneg _ _ _ _ hL =>
      intro x hx hxq _
      rw [hL] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · -- a skip of a count at 1 is none: it is multi-threaded
        rw [List.mem_singleton] at hx; subst hx
        simp only [InFlight.target] at hxq; subst hxq
        rw [ho] at ho₁; cases ho₁; omega
    | getClose _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | relCheck _ _ _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | staleCheck _ _ _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | relCommit _ _ _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | relAbort _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | staleAbort _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
    | @getInc _ _ _ w _ _ hsc hpt =>
      intro x hx hxq _
      by_cases hs : IsScalar w
      · rw [(hsc hs).2.2] at hx; exact .inl hx
      · obtain ⟨o₁, -, ho₁, -, -, -, -, hL⟩ := hpt hs
        rw [hL] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact .inl hx
        · -- an increment of a count at 1 skips none
          obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hx
          simp only [InFlight.target] at hxq; subst hxq
          rw [ho] at ho₁; cases ho₁
          rw [hrc] at hn
          exact absurd hn (by decide)
  | prim hp => exact hp.1.ledger.newPos (R := fun _ => False) hp.1.skipsUntracked id ho' hrc
  | stale hp =>
    intro x hx hxq hxs
    obtain ⟨-, hB⟩ := hp.ledger
    obtain ⟨g₁, hg, ha, -⟩ := hp
    obtain ⟨o₁, e₁⟩ := ha.some_of ho'
    have hu₁ : isUnshared o₁.1.rc = true := by rw [← ha.isUnshared_eq q e₁ ho', hrc]; decide
    have he : o = o₁ := ha.fixed q e₁
      (by simp only [isUnshared, Bool.or_eq_true, decide_eq_true_eq] at hu₁; omega) ho'
    subst he
    by_cases hk : ∃ b, x = .skippedInc b
    · obtain ⟨b, rfl⟩ := hk
      cases hxq
      by_cases hlt : s.L.count (.skippedInc b) < s'.L.count (.skippedInc b)
      · have := hB.le_sd b o hlt ho'
        have : Layout.rcStickyDrop < 0 := by decide
        omega
      · exact .inl (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hx; omega))
    · have hx₁ : x ∈ g₁.L := List.count_pos_iff.mp (by
        rw [← ha.count_other fun b e => hk ⟨b, e⟩]; exact List.count_pos_iff.mpr hx)
      exact hg.1.ledger.newPos (R := fun _ => False) hg.1.skipsUntracked id e₁ hrc x hx₁ hxq hxs
  | @mark M _ _ hm =>
    have hqM : q ∉ M := fun hqM => by
      rcases hm.heap with e | e
      · have := congrFun e q
        simp only [LeanHeap.markRc, hqM, ↓reduceIte, ho, Option.map_some] at this
        rw [ho'] at this
        have h2 := congrArg (Option.map fun o : Obj => o.1.rc) this
        simp only [Option.map_some, Option.some.injEq] at h2
        rw [hrc] at h2; exact absurd h2 (by unfold markMtRc; decide)
      · have := congrFun e q
        simp only [LeanHeap.markRc, hqM, ↓reduceIte, ho, Option.map_some] at this
        rw [ho'] at this
        have h2 := congrArg (Option.map fun o : Obj => o.1.rc) this
        simp only [Option.map_some, Option.some.injEq] at h2
        rw [hrc] at h2; exact absurd h2 (by decide)
    exact hm.ledger.1.newPos hm.ledger.2 hqM ho' hrc
  | assumed _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
  | write _ _ _ _ _ _ _ _ _ _ _ hL => intro x hx _ _; rw [hL] at hx; exact .inl hx
  | del hdl =>
    obtain ⟨hL, hsk⟩ := hdl.ledger hsh
    rcases hL with hL | ⟨L₂, y, z, -, he, h₂⟩
    · exact hL.newPos (R := fun _ => False) hsk id ho' hrc
    · intro x hx _ hs
      rw [he] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact .inl hx
        · obtain ⟨c, rfl⟩ := h₂ x hx; exact .inr (show (0 : Int) < 1 by decide)
      · rw [List.mem_singleton.mp hx] at hs; cases hs
  | alloc ha => intro x hx _ _; rw [ha.kept.1] at hx; exact .inl hx
  | slot _ ha =>
    intro x hx _ hs
    have := ha.count_other (x := x) fun z e => by subst e; cases hs
    exact .inl (List.count_pos_iff.mp (by rw [← this]; exact List.count_pos_iff.mpr hx))
  | update hu => intro x hx _ _; rw [hu.ledger] at hx; exact .inl hx
  | walk hw =>
    obtain ⟨N, hW⟩ := hw.writes
    have hqN : q ∉ N := fun hqN => by
      have := congrFun (congrArg AllocView.heap hW.2.2.1.1) q
      simp only [LeanHeap.markRc, hqN, ↓reduceIte, ho, Option.map_some] at this
      rw [ho'] at this
      have h2 := congrArg (Option.map fun o : Obj => o.1.rc) this
      simp only [Option.map_some, Option.some.injEq] at h2
      rw [hrc] at h2; exact absurd h2 (by unfold markMtRc; decide)
    exact hW.ledger.1.newPos hW.ledger.2 hqN ho' hrc
  | cleanup hc =>
    cases hc with
    | spendLive _ _ _ hp =>
      exact hp.1.ledger.newPos (R := fun _ => False) hp.1.skipsUntracked id ho' hrc
    | spendDel _ _ _ hdl =>
      obtain ⟨hL, hsk⟩ := hdl.ledger hsh
      rcases hL with hL | ⟨L₂, y, z, -, he, h₂⟩
      · exact hL.newPos (R := fun _ => False) hsk id ho' hrc
      · intro x hx _ hs
        rw [he] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact .inl hx
          · obtain ⟨c, rfl⟩ := h₂ x hx; exact .inr (show (0 : Int) < 1 by decide)
        · rw [List.mem_singleton.mp hx] at hs; cases hs
    | release _ _ _ _ e => subst e; intro x hx _ _; exact .inl hx
    | erase _ _ _ _ _ e => subst e; intro x hx _ _; exact .inl hx
    | spendCheck _ _ _ _ _ _ _ _ _ _ _ _ e => subst e; intro x hx _ _; exact .inl hx
    | spendCommit _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL]; intro x hx _ _; exact .inl hx
    | spendAbort _ _ _ _ e => subst e; intro x hx _ _; exact .inl hx

/-- `EnvStep.newPos` at `P = ⊥` (the name kept for `EnvStep`). -/
theorem EnvStep.newPos {c p : Nat → Nat} {s s' : GState} (h : EnvStep A Ψ Q hf c p s s')
    (hsh : s.DelShape) {q : Nat} {o : Obj} (ho : s.V.heap q = some o) (hrc : o.1.rc = 1)
    (hH : s'.V.heap q = s.V.heap q) (hng : s.NoGain s' q)
    (hu : ∀ y oy, s.V.heap y = some oy → oy.2.refs.count q = s.L.count (.stale y q))
    (hwf : ∀ w ∈ s.writers, w.WF s) :
    ∀ x ∈ s'.L, x.target = q → x.src = none → x ∈ s.L ∨ 0 < x.weight :=
  EnvStepP.newPos (P := fun _ => False) h hsh ho hrc hH hng hu hwf

/-- **A holder of the call's**: an object the call holds exclusively,
with no `stale` entry from it. -/
def Holder (s : RunState) (q : Nat) : Prop :=
  GlobalExclusive s.g.V.heap s.g.held s.mine s.g.L q ∧ ∀ y, s.g.L.count (.stale q y) = 0

/-- **The call's own step keeps a holder it does not touch**: consuming
and producing no reference to it, its heap entry unchanged. -/
theorem OwnStep.keepHolder {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {q : Nat} (hx : Holder s q) (hc : c q = 0) (hp : p q = 0)
    (hH : s'.g.V.heap q = s.g.V.heap q) : Holder s' q := by
  have hd' := (h.discipline hd).2.1
  have hSO : StaleOnly s.g.L q := hx.1.staleOnly
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · -- a step of the call's own marking: the counts and the `stale` entries kept
    have he : EnvStep A [] Q hf (fun _ => 0) (fun _ => 0) s.g s'.g := .walk hw.step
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

/-- **Another thread's step keeps the call's holders**, unchanged: it
cannot reach them (`GlobalExclusive.not_accessible`,
`GlobalExclusive.not_delAccess`), and no marking reserves them, the
call seeing them (`Discipline.reserved`). -/
theorem OtherStep.keepHolder {c p : Nat → Nat} {s s' : RunState} (h : OtherStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {q : Nat} (hx : Holder s q) :
    Holder s' q ∧ s'.g.V.heap q = s.g.V.heap q := by
  have hd' := (h.discipline hd).2.1
  have hG := hd.inv.1
  have hsh := hd.deletions
  have hex := hx.1
  obtain ⟨⟨o, ho, hrc⟩, hm1, hh1, -⟩ := hex
  have na := GlobalExclusive.not_accessible (hf := hf) hx.1
  have nd := GlobalExclusive.not_delAccess hx.1 hG
  -- no marking reserves it but the call's own, which no other thread's step changes
  have nr' : ¬ s.g.Reserved q ∨ s.g.CallReserved q := by
    by_cases hcr : s.g.CallReserved q
    · exact .inr hcr
    · exact .inl fun hr => (hd.reserved q hr).1 hcr (.root (.inl (by omega)))
  obtain ⟨hH, hst⟩ : s'.g.V.heap q = s.g.V.heap q ∧
      ∀ y, s'.g.L.count (.stale q y) = s.g.L.count (.stale q y) := by
    rcases nr' with nr | hcr
    · exact h.keeps_unreached hsh (fun _ x hx => hd.pendAccessible hx) (by rw [ho]; rfl) na nd nr
    · exact h.callFrame hd hcr
  have ho' : s'.g.V.heap q = some o := by rw [hH, ho]
  -- no object gains an edge to it: the other threads store only what they reach
  have hng : s.g.NoGain s'.g q := fun y o' hy => Nat.le_of_not_lt fun hlt => by
    rcases h.stores y o' q hy hlt with h0 | ha | ⟨-, op, hop, -, hpx⟩
    · rw [ho] at h0; cases h0
    · exact na ha.accessible
    · exact na (hd.opAccessible hop hpx)
  have hc : c q = 0 := by have := h.notCall q; omega
  have hp : p q = 0 := Classical.byContradiction fun hp => by
    rcases h.access_acquired q (by omega) with h0 | ha | ⟨-, ha⟩ | ⟨hwk, hr⟩ | ⟨hcl, hpr⟩ |
        ⟨-, op, hop, -, hpx⟩
    · rw [ho] at h0; cases h0
    · exact na ha.accessible
    · exact nd ha
    · rcases nr' with nr | -
      · exact nr hr
      · have := congrFun (h.step.zero_of_marks hwk.marks_ne) q; exact hp this
    · exact na (hpr.trans_roots fun r hr => .root (.inl (by
        have := h.notCall r; have := hcl.markHeld r; omega)))
    · exact na (hd.opAccessible hop hpx)
  have hh' : s'.g.held q = 1 := by rw [h.step.held q]; omega
  have hm' : s'.mine q = 1 := by rw [h.mine_eq]; exact hm1
  have hSO : StaleOnly s.g.L q := hx.1.staleOnly
  have hL : StaleOnly s'.g.L q := hd'.inv.1.staleOnly_of_one ho' hrc hh' fun x hx' hxq hs => by
    rcases h.step.newPos hsh ho hrc hH hng hx.1.2.2.2.2.2 hd.pendingEdge.wf x hx' hxq hs with hx' | hw
    · have := hSO x hx' hxq; rw [hs] at this; cases this
    · exact hw
  exact ⟨⟨hd'.inv.1.exclusive (fun y => by have := hd'.held_ge y; omega) (by omega) hL ho' hrc,
    fun y => by rw [hst y]; exact hx.2 y⟩, hH⟩

theorem incRefN_zero_range {rc : Int} (hr : RcRange rc) : incRefN rc 0 = rc := by
  simp only [RcRange, Layout.intMin, Layout.intMax] at hr
  unfold incRefN
  simp only [show ¬ (0 : Nat) > Layout.rcIncMax by decide, ↓reduceIte]
  split
  · unfold wrap32; omega
  · split
    · unfold wrap32; omega
    · rfl

/-- **A primitive that consumes no reference keeps every object it
produces no reference to**: only `lean_inc_ref_n` and scratch writes
consume nothing, and an increment by `0` leaves the count. -/
theorem Prim.heap_keep {c p : Nat → Nat} {s : GState} {V' : AllocView} {rd' : ByteReader}
    {L' : List InFlight} (h : Prim A c p s V' rd' L') (hc : ∀ y, c y = 0) {q : Nat}
    (hp : p q = 0) : V'.heap q = s.V.heap q := by
  cases h with
  | scratch => rfl
  | @incRefN _ a n o _ _ _ ho hr _ _ _ hi =>
    obtain ⟨o₁, ho₁, rfl, -, -⟩ := hi
    rw [ho] at ho₁; cases ho₁
    show s.V.heap.setRc a (LeanObjectModel.incRefN o.1.rc n) q = s.V.heap q
    by_cases e : q = a
    · subst e
      simp only [↓reduceIte] at hp
      subst hp
      rw [incRefN_zero_range hr]
      simp only [LeanHeap.setRc, ↓reduceIte, ho, Option.map_some]
    · simp [LeanHeap.setRc, e]
  | @decRefLive _ a => exact absurd (hc a) (by simp [single])
  | @decRef _ _ a => exact absurd (hc a) (by simp [single])
  | @decRefCold _ _ a => exact absurd (hc a) (by simp [single])
  | @freeObject _ _ a => exact absurd (hc a) (by simp [single])
  | @miFree _ _ a => exact absurd (hc a) (by simp [single])
  | @copySarray _ _ _ a => exact absurd (hc a) (by simp [single])
  | @copyString _ _ _ a => exact absurd (hc a) (by simp [single])
  | @copyArray _ _ _ a => exact absurd (hc a) (by simp [single])
  | @sarrayEnsure _ _ _ a => exact absurd (hc a) (by simp [single])
  | @stringEnsure _ _ _ a => exact absurd (hc a) (by simp [single])
  | @arrayEnsure _ _ _ a => exact absurd (hc a) (by simp [single])

/-- The call's own step for protected objects `Q'` is one for any fewer
`Q`, its marking's check (`Qm`) kept. -/
theorem OwnStepM.mono {Q Q' Qm : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hQ : ∀ x, Q x → Q' x) (h : OwnStepM A Ψ Q' Qm hf c p s s') : OwnStepM A Ψ Q Qm hf c p s s' := by
  cases h with
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact .prim step (fun x o hx => stQ x o (hQ x hx)) consumed mine access mineTok hfTok idle
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    exact .alloc step consumed mine others mineTok hfTok reads (fun x o hx => stQ x o (hQ x hx))
      marks idle pend
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact .update (step.mono hQ) own priv consumed mine mineTok hfTok idle keeps
  | thunk obj write isThunk shared notQ notD noStale reach view hc hp consumed consumedHeld mine held
      publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok idle pend =>
    exact .thunk obj write isThunk shared (fun hq => notQ (hQ _ hq)) notD noStale reach view hc hp
      consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter
      mineTok hfTok idle pend
  | refx hrefx =>
    obtain ⟨obj, write, ok, notQ, notD, noStale, reach, view, hc, hp, consumed, consumedHeld, mine,
        held, ledger, D, dels, raw, resv, marks, writes, objAt, stutter, mineTok, hfTok, idle,
        pend, nonnull, noWin⟩ := hrefx
    exact .refx ⟨obj, write, ok, fun hq => notQ (hQ _ hq), notD, noStale, reach, view, hc, hp,
      consumed, consumedHeld, mine, held, ledger, D, dels, raw, resv, marks, writes, objAt, stutter,
      mineTok, hfTok, idle, pend, nonnull, noWin⟩
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact .walk (step.mono hQ) others calls one mine mineTok hfTok c0 p0

/-- **The call's own step that consumes no reference keeps every
allocated object of `Q` it produces no reference to**: a primitive's
(`Prim.heap_keep`), or an allocator step's, which consuming nothing
changes no object but a new one; an in-place update changes an object
outside `Q` (`UpdateStep.notQ`), as a shared thunk's or ref's write does, so a run keeping the holders is one
whose own steps' `Q` includes them (`TempRun.ofGRun`). -/
theorem OwnStep.heap_keep {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hc : ∀ y, c y = 0) {q : Nat} (hp : p q = 0) (hq : Q q) : s'.g.V.heap q = s.g.V.heap q := by
  cases h with
  | prim step => exact step.1.heap_keep hc hp
  | alloc ha =>
    rcases ha.heap q with e | ⟨-, -, -, -, -, hps⟩ | ⟨-, -, -, -, hcs, -⟩
    · exact e
    · exact absurd (congrFun hps q) (by rw [hp]; simp [single])
    · exact absurd (congrFun hcs q) (by rw [hc q]; simp [single])
  | update hu => exact hu.heap_ne fun e => hu.notQ (e ▸ hq)
  | @thunk t _ _ _ _ _ _ notQ _ _ _ view =>
    have hne : q ≠ t := fun e => notQ (by rw [← e]; exact hq)
    rw [view]; simp [LeanHeap.set, hne]
  | @refx t _ _ hrefx =>
    obtain ⟨_, _, _, notQ, _, _, _, view, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _⟩ := hrefx
    have hne : q ≠ t := fun e => notQ (by rw [← e]; exact hq)
    rw [view]; simp [LeanHeap.set, hne]
  | walk step =>
    obtain ⟨N, hW⟩ := step.writes
    exact hW.heap_eq fun hqN => (hW.2.1 q hqN).1 hq

/-- A holder is allocated. -/
theorem Holder.isSome {s : RunState} {q : Nat} (h : Holder s q) : (s.g.V.heap q).isSome := by
  obtain ⟨⟨o, ho, -⟩, -⟩ := h.1; rw [ho]; rfl

/-- No object with no `stale` entry from it has a slot to a holder: the
holder's one reference is the call's. -/
theorem Holder.refs_zero {s : RunState} {q b : Nat} (h : Holder s q) {ob : Obj}
    (hb : s.g.V.heap b = some ob) (hst : ∀ y, s.g.L.count (.stale b y) = 0) :
    ob.2.refs.count q = 0 := by
  rw [h.1.2.2.2.2.2 b ob hb, hst]

/-- **The call's own step makes a holder of a new object at the count 1
it produces the one reference to**: absent before, nobody held a
reference to it, nor any `stale` entry from it, and the step's new
entries about it are positive corrections. -/
theorem OwnStep.newHolder {c p : Nat → Nat} {s s' : RunState} (h : OwnStep A Ψ Q hf c p s s')
    (hd : Discipline Q hf s) {q : Nat} {o' : Obj} (hq0 : s.g.V.heap q = none)
    (hq1 : s'.g.V.heap q = some o') (hrc : o'.1.rc = 1) (hp : p q = 1) : Holder s' q := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · rw [hw.p0] at hp; cases hp
  have hd' := (h.discipline hd).2.1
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

/-! ### Dot names at `P = ⊥` (SC-2)

This file's lemmas used with dot notation on a merged name that is an
`abbrev` of a `P`-indexed definition at `P = ⊥`, restated in the `P`
namespace at their merged types, so the dot name resolves on a
hypothesis of the unfolded type too. A later theorem at a general `P`
(SC-2P) takes the name in place of its entry here. -/

/-- `OtherStep.keepHolder` under the dot name of `OtherStepP`, at `P = ⊥`. -/
theorem OtherStepP.keepHolder : type_of% @OtherStep.keepHolder := @OtherStep.keepHolder

end LeanObjectModel
