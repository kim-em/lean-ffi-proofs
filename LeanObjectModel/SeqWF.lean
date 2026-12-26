/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelyPublish
public import LeanObjectModel.TempRunOnEmbed
public import LeanObjectModel.SeqR

/-!
# The sequenced spine's well-formedness, generically (OPSPLIT 3, OP3-5)

Not trusted (docs/TRUST.md, *Not trusted*): definitions that are proof
devices, and lemmas. What a sequenced run's own edges (`OwnE_R`) and the
other threads' edges (`OtherStepT`) keep of a state's layout and tokens:
- the layout with extra exceptions across the call's own edges
  (`OwnE_R.laidY`), its tokens (`OwnE_R.tokens`), its fresh objects
  (`OwnE_R.fresh`), a writer's finish (`OwnE_R.finish_facts`,
  `PendStepX.finish_scalar_newVisible`);
- laid out but for exempt empty arrays (`RunState.LaidE`), an object the
  call holds exclusively (`CallExcl`), and both kept by the other threads'
  edges (`OtherStepT.excl_frame`, `OtherStepT.laidE`).
-/

@[expose] public section

namespace LeanObjectModel
variable {A : AddrProfile}

/-! ## The layout across the call's own edges, with extra exceptions

Not trusted (docs/TRUST.md, *Not trusted*): lemmas only. -/

section LaidY

variable {Ψ : RetPolicy} {hf : Nat → Nat}

/-- **Closing a layout to the run's exceptions**: a layout after a step
whose exceptions `X` hold of no present object off the deletion list that
the call sees and `Y'` leaves out is one off the run's exceptions widened
by `Y'`. -/
theorem AllocView.LaidOff.closeY {s' : RunState} {X Y' : Nat → Prop}
    (hl : s'.g.V.LaidOff A X s'.g.rd)
    (hX : ∀ b, (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → ¬ Y' b → ¬ X b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd :=
  hl.mono_on fun b hb hXb => Classical.byContradiction fun hn =>
    hX b hb (fun h => hn (.inl h)) (Classical.byContradiction fun h => hn (.inr (.inl h)))
      (fun h => hn (.inr (.inr h))) hXb

/-- **An exception before a step that keeps the deletion list is none
after**, for an object the call sees after it and saw before it: off the
deletion list, seen, and off `Y` (`Y` carried to `Y'` on what the call
sees after the step). -/
theorem exc_back {s s' : RunState} {Y Y' : Nat → Prop} (hD : s'.g.D = s.g.D)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b)
    {b : Nat} (hb : (s'.g.V.heap b).isSome) (hbD : b ∉ s'.g.D) (hv : Visible hf s' b)
    (hY' : ¬ Y' b) (hv0 : Visible hf s b) : ¬ (b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) := by
  rintro (h | h | h)
  · exact hbD (hD ▸ h)
  · exact h hv0
  · exact hY' (hY b h hb hbD hv)

/-- **A step of the call's own marking keeps the layout**, the exceptions
widened by `Y` before and `Y'` after (`OwnWalk.laidP` at the `DisciplineB`
level). -/
theorem OwnWalk.laidY {Pw Q Q₁ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (hw : OwnWalk A Q hf c p s s') (hd : DisciplineB Q₁ Pw hf s) {Y Y' : Nat → Prop}
    (hV : s.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s.g.rd)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd := by
  obtain ⟨N, hW⟩ := hw.step.writes
  have hl := hV.markWrites (fun c hc => by
      obtain ⟨o, ho, -⟩ := (hW.2.1 c hc).2.2.2.1; simp [LeanHeap.Live, ho])
    (fun c _ o ho hX => markMtRc_range (Obj.rcRange (hV.1.objAt ho hX).2.1)) hW.2.2.1
  exact hl.closeY fun b hb hbD hv hY' =>
    exc_back hw.step.kept.1 hY hb hbD hv hY' (hw.visible_backB hd hv).2

/-- **The call's legacy own steps keep the layout**, the exceptions
widened by `Y` before and `Y'` after (`OwnStepM.laidP` at the
`DisciplineB` level): what the call sees after the step it saw before, or
is fresh, and a fresh object is encoded by the step's own contract. -/
theorem OwnStepM.laidY {Pw Qm Q Q₁ : Nat → Prop} {c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hd : DisciplineB Q₁ Pw hf s) {Y Y' : Nat → Prop}
    (hV : s.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s.g.rd)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd := by
  rcases h.facts_or hd.inv with hF | hw
  rotate_left
  · exact hw.laidY hd hV hY
  have hl : s'.g.V.LaidOff A
      (fun b => (b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) ∧ (s.g.V.heap b).isSome) s'.g.rd := by
    cases h with
    | prim hp => exact hp.1.laid hV.present
    | alloc ha _ _ _ _ _ hreads => exact ha.laidOwn (fun x o h h' => (hreads x o h h').1) hV.present
    | update hu =>
      rw [hu.view]; exact hV.present.setObj hu.obj hu.act.extent hu.writes fun _ => hu.objAt
    | thunk obj write _ _ _ _ _ _ view _ _ _ _ _ _ _ _ _ _ _ _ _ writes objAt =>
      rw [view]; exact hV.present.slotWrite obj (SlotWrite.extent write) writes objAt
    | refx hrefx =>
      obtain ⟨obj, write, _, _, _, _, _, view, _, _, _, _, _, _, _, _, _, _, _, _, writes, objAt,
          _, _, _, _, _, _⟩ := hrefx
      rw [view]; exact hV.present.slotWrite obj (SlotWrite.extent write) writes objAt
    | walk step => exact absurd hF.marks step.marks_ne
  refine hl.closeY fun b hb hbD hv hY' hX => ?_
  rcases h.visible_backB hd hv with ⟨-, hv0⟩ | ⟨h0, -⟩
  · exact exc_back hF.D hY hb hbD hv hY' hv0 hX.1
  · simp [h0] at hX

end LaidY

/-! ### The call's writer steps -/

section WriterShape

variable {Q : Nat → Prop} {hf : Nat → Nat}

/-- **The shape of a writer step of the call's** (`OwnStepS.writer`'s
premises): a start or a store, which change the heap only at a writer's
destination after them, keep the `stale` entries, the deletion list and
the markings, give the call no reference it did not hold, and remove no
operation in flight; or a finish,
which keeps the view, the bytes, the ledger, the deletion list and the
markings, and returns the writer's parked references to the call. The
other arms of `PendStepX` change the count of an operation that is no
writer, which the step's `own` excludes (as in `DisciplineS.ownWriter`). -/
theorem PendStepX.ownShape {P : Nat → Prop} {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (hd : DisciplineS Q P hf W s) (step : PendStepX A c p s.g s'.g)
    (own : ∀ op, s'.g.pend.count op ≠ s.g.pend.count op →
      ∃ w, op = .writer w ∧ (w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g))
    (mine : s'.mine = fun q => s.mine q + s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q +
      p q - c q - s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q) :
    (∃ Z : Nat → Prop, (∀ z, Z z → ∃ w ∈ s'.g.writers, z = w.dst) ∧
      (∀ z, Z z → (s.g.V.heap z).isSome) ∧
      (∀ x, ¬ Z x → s'.g.V.heap x = s.g.V.heap x) ∧
      (∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x)) ∧
      s'.g.D = s.g.D ∧ s'.g.marks = s.g.marks ∧ (∀ q, s'.mine q ≤ s.mine q) ∧
      s.g.pend.length ≤ s'.g.pend.length) ∨
    (∃ w o, .writer w ∈ s.g.pend ∧ w.dst ∈ W ∧ s'.g.pend = s.g.pend.erase (.writer w) ∧ w.out = [] ∧
      s'.g.V = s.g.V ∧ s'.g.rd = s.g.rd ∧ s'.g.L = s.g.L ∧ s'.g.D = s.g.D ∧
      s'.g.marks = s.g.marks ∧ s.g.V.heap w.dst = some o ∧ ObjAt A s.g.rd w.dst o ∧
      ∀ q, s'.mine q = s.mine q + w.parked q) := by
  have hold : ∀ q, s.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
      s.g.callPark (· ∈ W) q :=
    GState.callPark_congrP fun v hv => GState.mem_callW_old (List.mem_map_of_mem hv)
  have hno : ∀ op, (∀ w, op ≠ .writer w) → s'.g.pend.count op = s.g.pend.count op :=
    fun op hop => Classical.byContradiction fun hne => by
      obtain ⟨w, e, -⟩ := own op hne; exact hop w e
  have hmap0 : ∀ (l : List PendingOp) (x y : PendingOp), y ≠ x →
      (l.map fun op => if op = x then y else op).count x = 0 := fun l x y hxy =>
    List.count_eq_zero.mpr fun hm => by
      obtain ⟨b, -, e⟩ := List.mem_map.mp hm
      by_cases hb : b = x
      · simp only [hb, ↓reduceIte] at e; exact hxy e
      · simp only [hb, ↓reduceIte] at e
  generalize hg : s.g = g at step
  generalize hg' : s'.g = g' at step
  cases step with
  | @start _ _ w h cap hcur hout hdst _ hrc hsz hnD hnR hheld1 hns hneg hdsts hsrc _ hV hheld hL hD
      hdels hraw hresv hmarks hpend _ _ =>
    subst hg hg'
    have hcw : w.dst ∈ W ∨ w.dst ∈ s.g.callW W s'.g := by
      obtain ⟨v, e, hv⟩ := own (.writer w) (by rw [hpend]; simp)
      cases e; exact hv
    have hwr : s'.g.writers = w :: s.g.writers := by
      unfold GState.writers; rw [hpend]; simp [PendingOp.writer?]
    have hnew : ∀ v ∈ s'.g.writers, ((v.dst ∈ W ∨ v.dst ∈ s.g.callW W s'.g) ↔ v.dst ∈ w.dst :: W) :=
      fun v hv => by
        rw [hwr] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨fun _ => List.mem_cons_self, fun _ => hcw⟩
        · rw [GState.mem_callW_old (List.mem_map_of_mem hv), List.mem_cons]
          exact ⟨.inr, fun h => h.resolve_left (hdsts v hv)⟩
    have hcp : ∀ q, s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
        s.g.callPark (· ∈ W) q + w.parked q := fun q => by
      rw [GState.callPark_congrP hnew, GState.callPark_start hpend hdsts]
    refine .inl ⟨fun _ => False, fun _ h => h.elim, fun _ h => h.elim, fun x _ => by rw [hV], fun y x => by rw [hL],
      hD, hmarks, fun q => ?_, by rw [hpend]; simp⟩
    rw [mine]; simp only; rw [hold, hcp]; omega
  | @store _ _ w h cap xs a hmem _ hdst hlen hcopy hfill _ _ hV hheld hL hD hdels hraw hresv hmarks
      hpend _ _ _ _ _ _ =>
    subst hg hg'
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwr' : s'.g.writers = s.g.writers.map fun x => if x = w then w.stored a else x := by
      unfold GState.writers; rw [hpend, PendingOp.writers_map]
    have hdsts : s'.g.writers.map (·.dst) = s.g.writers.map (·.dst) := by
      rw [hwr', List.map_map]
      refine List.map_congr_left fun x _ => ?_
      by_cases e : x = w
      · subst e; simp only [Function.comp, ↓reduceIte]; rfl
      · simp only [Function.comp, e, ↓reduceIte]
    have hW : w.dst ∈ W := by
      obtain ⟨v, e, hv⟩ := own (.writer w) (by
        rw [hpend, hmap0 _ _ _ (fun e => by
          injection e with e; have := congrArg EdgeWriter.cursor e; simp [EdgeWriter.stored] at this)]
        have := List.count_pos_iff.mpr hmem; omega)
      cases e; exact (GState.mem_callW_old (List.mem_map_of_mem hwm)).mp hv
    have hph1 : s.g.pendHeld w.dst ≤ 1 := by
      have := hd.committed w.dst; have := (hd.pendingEdge.wf w hwm).held; omega
    have hk := GState.writer_count_one hmem hph1
    have hnew : ∀ q, s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
        s'.g.callPark (· ∈ W) q :=
      GState.callPark_congrP fun v hv => GState.mem_callW_old (by rw [← hdsts]; exact List.mem_map_of_mem hv)
    have hcp := GState.callPark_store (W := W) hpend hk hW hfill
    have hws : w.stored a ∈ s'.g.writers := by
      rw [hwr']; exact List.mem_map.2 ⟨w, hwm, by simp⟩
    refine .inl ⟨(· = w.dst), fun z hz => ⟨w.stored a, hws, hz⟩,
      fun z hz => by subst hz; simp [hdst], fun x hx => ?_, fun y x => ?_,
      hD, hmarks, fun q => ?_, by rw [hpend, List.length_map]; exact Nat.le_refl _⟩
    · rw [hV]; simp [LeanHeap.set, hx]
    · rw [hL]; split
      · rw [List.count_append]; simp
      · rfl
    · rw [mine]; simp only; rw [hold, hnew]; have := hcp q; omega
  | @finish _ _ w o hmem _ hout ho hobj hV hrd hheld hL hD hdels hraw hresv hmarks hpend =>
    subst hg hg'
    have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hmem, rfl⟩
    have hwr : s'.g.writers = s.g.writers.erase w := by
      unfold GState.writers; rw [hpend, PendingOp.writers_erase_writer]
    have hwb : ∀ {v}, v ∈ s'.g.writers → v ∈ s.g.writers := fun hv => by
      rw [hwr] at hv; exact List.mem_of_mem_erase hv
    have hW : w.dst ∈ W := by
      obtain ⟨v, e, hv⟩ := own (.writer w) (by
        rw [hpend, List.count_erase_self]; have := List.count_pos_iff.mpr hmem; omega)
      cases e; exact (GState.mem_callW_old (List.mem_map_of_mem hwm)).mp hv
    have hnew : ∀ q, s'.g.callPark (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) q =
        s'.g.callPark (· ∈ W) q :=
      GState.callPark_congrP fun v hv => GState.mem_callW_old (List.mem_map_of_mem (hwb hv))
    have hcp := GState.callPark_finish (W := W) hpend hmem hW
    refine .inr ⟨w, o, hmem, hW, hpend, hout, hV, hrd, hL, hD, hmarks, ho, hobj, fun q => ?_⟩
    rw [mine]; simp only; rw [hold, hnew]; have := hcp q; omega
  | @begin _ _ a n l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    subst hg hg'
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @commit _ _ a n l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.acquire a n l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getOpen _ _ x v _ _ l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @getInc _ _ x v l hmem _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCheck _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getCommit _ _ x v l _ _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .checked l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getSkip _ _ x v l _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.refGet x v .open l) fun _ e => by cases e
    rw [hp, hmap0 _ _ _ (by simp)] at this; have := List.count_pos_iff.mpr hmem; omega
  | @getClose _ _ x v _ _ l hmem _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ =>
    subst hg hg'
    have := hno (.refGet x v .incd l) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.release t a) fun _ e => by cases e
    rw [hp] at this; simp at this
  | @relCommit _ _ t a _ hmem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @relAbort _ _ t a hmem _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.release t a) fun _ e => by cases e
    rw [hp, List.count_erase_self] at this; have := List.count_pos_iff.mpr hmem; omega
  | @staleCheck _ _ t a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp =>
    subst hg hg'
    have := hno (.staleCheck t a) fun _ e => by cases e
    rw [hp] at this; simp at this

end WriterShape

section LaidYS

variable {Ψ : RetPolicy} {hf : Nat → Nat}

/-- A stale test's step (`EnvStale`) keeps the layout, whatever the
exceptions. -/
theorem EnvStale.laidOffAny {c p : Nat → Nat} {s s' : GState} (h : EnvStale A c p s s')
    {X : Nat → Prop} (hV : s.V.LaidOff A X s.rd) : s'.V.LaidOff A X s'.rd := by
  obtain ⟨g₁, hg, ha, -⟩ := h
  exact ha.laid (hg.1.laid hV)

/-- **An allocator step of the call's keeps the layout but for what its
fresh objects' reads leave out**: as `AllocStep.laidOwn`, an adopted
object not encoded where it stands taken among the exceptions `Z` its
reads give. -/
theorem AllocStep.laidNew {X Z : Nat → Prop} {c p : Nat → Nat} {s s' : GState}
    (h : AllocStep A c p s s')
    (hreads : ∀ x o, s.V.heap x = none → s'.V.heap x = some o → ObjAt A s'.rd x o ∨ Z x)
    (hV : s.V.LaidOff A X s.rd) : s'.V.LaidOff A (fun b => X b ∨ Z b) s'.rd := by
  have hV' : s.V.LaidOff A (fun b => X b ∨ Z b) s.rd := hV.mono fun _ h => .inl h
  cases h with
  | alloc h0 hok hap hV₁ hw => rw [hV₁]; exact hV'.addPending h0 hok hap hw
  | reserve hok hap hV₁ hw =>
    rw [hV₁]; exact hV'.addPending (by unfold miMallocExtent; decide) hok hap hw
  | init _ hp hq hqm hV₁ hw => rw [hV₁]; exact hV'.writePending hp hq hqm hw
  | free _ hp hV₁ hw => rw [hV₁]; exact hV'.freePending hp hw
  | @adopt _ _ a o _ hp ha hwf _ _ hV₁ hrd =>
    have ha' : s'.V.heap a = some o := by rw [hV₁, AllocView.publish_heap]; simp [LeanHeap.set]
    rw [hV₁, hrd]
    rcases hreads a o ha ha' with ho | hz
    · rw [hrd] at ho; exact hV'.publish hp ho
    · exact hV'.adopt hp (Obj.extent_ge hwf) (.inr hz)
  | retire ho _ _ hb _ _ hV₁ hrd => rw [hV₁, hrd]; exact (hV'.retire ho hb).1

/-- Objects whose bytes encode them may leave the exceptions. -/
theorem AllocView.LaidOff.cut {X S : Nat → Prop} {V : AllocView} {rd : ByteReader}
    (hl : V.LaidOff A X rd) (hS : ∀ b o, V.heap b = some o → S b → ObjAt A rd b o) :
    V.LaidOff A (fun b => X b ∧ ¬ S b) rd :=
  ⟨⟨fun a o ha h => (Classical.em (S a)).elim (hS a o ha)
      fun hn => hl.1.1 a o ha fun hx => h ⟨hx, hn⟩, hl.1.2⟩, hl.2⟩

/-- **What the call sees after a step it saw before**, for a step that
changes the heap only at objects the call does not see after it (`Z`),
keeps the `stale` entries, the deletion list and the markings, and gives
the call no reference: every root and edge of the reach after it was one
before it. -/
theorem Visible.back_frame {s s' : RunState} {Z : Nat → Prop}
    (hZ : ∀ z, Z z → ¬ Visible hf s' z) (hH : ∀ x, ¬ Z x → s'.g.V.heap x = s.g.V.heap x)
    (hL : ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x))
    (hD : s'.g.D = s.g.D) (hm : s'.g.marks = s.g.marks) (hmine : ∀ q, s'.mine q ≤ s.mine q)
    {b : Nat} (hb : Visible hf s' b) : Visible hf s b := by
  induction hb with
  | @root r hr =>
    have hr' : ¬ Z r := fun hz => hZ r hz (.root hr)
    rcases hr with hr | ⟨⟨o, ho, hu, hmk⟩, hrD⟩
    · exact .root (.inl (by have := hmine r; omega))
    · refine .root (.inr ⟨⟨o, by rw [← hH r hr']; exact ho, hu, hmk.imp_right fun h h' => h ?_⟩,
        by rw [← hD]; exact hrD⟩)
      unfold GState.Marked at h' ⊢; rw [hm]; exact h'
  | @edge y z o hy ho hlt hP ih =>
    have hy' : ¬ Z y := fun hz => hZ y hz hy
    exact .edge ih (by rw [← hH y hy']; exact ho) (by rw [← hL]; exact hlt) hP

/-- **A layout after a step, off the exceptions before it, is one off the
run's**, for a step keeping the deletion list after which the call sees
only what it saw before. -/
theorem laidY_of_back {s s' : RunState} {Y Y' : Nat → Prop}
    (hl : s'.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s'.g.rd)
    (hD : s'.g.D = s.g.D)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b)
    (hvb : ∀ b, Visible hf s' b → Visible hf s b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd :=
  hl.closeY fun b hb hbD hv hY' => exc_back hD hY hb hbD hv hY' (hvb b hv)

end LaidYS

section OwnStepSLaid

variable {Ψ : RetPolicy} {hf : Nat → Nat}

/-- **The call's own step keeps the layout**, its exceptions widened by
`Y` before and `Y'` after (`hY`: what leaves `Y` and the call sees after
the step is in `Y'`). Its legacy arms are `OwnStepM.laidY`'s; a check
opened changes only the operations in flight; a checked landing, a stale
skip, a writer's settling or landing changes only a count, the call seeing
after it what it saw before (their `visible_back`); a writer's start or
store writes only its destination, hidden after it (`PendingEdgesWF.hidden`,
the writers' records after the step, `DisciplineS.ownWriter_core`); a get
makes nothing newly visible (`DisciplineS.ownGetV`).

The fresh-object hypothesis `hnew` is the only premise that newly visible
objects are encoded, for objects absent before the step: an adoption whose
reads leave its size word ahead (`OwnStepS.alloc`'s second branch) is
encoded or in `Y'`. A writer's finish makes its destination visible, which
the proof discharges from `PendStepX.finish`'s own `ObjAt` premise; what
else it makes visible (the references it returns to the call, and what they
and the destination reach) is `hfin`'s: encoded or in `Y'`. The decimal
path discharges `hnew` from `OwnStepS.alloc`'s reads (and `DecPrivForm`'s
`ObjAt` clause), the fill destination in `Y'`, and `hfin` through the
scalar fill argument (`PendStepX.finish_scalar_newVisible`: a scalar fill's
finish makes only its destination newly visible). -/
theorem OwnStepS.laidY {Q₀ Q P : Nat → Prop} {tid : Nat} {W : List Nat} {c p : Nat → Nat}
    {s s' : RunState}
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hd : DisciplineS Q P hf W s) (_hQ₀ : ∀ a, Q₀ a → Q a) (_hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {Y Y' : Nat → Prop}
    (hV : s.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s.g.rd)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b)
    (hnew : ∀ b o, s.g.V.heap b = none → s'.g.V.heap b = some o → ObjAt A s'.g.rd b o ∨ Y' b)
    (hfin : ∀ w, .writer w ∈ s.g.pend → s'.g.pend = s.g.pend.erase (.writer w) →
      ∀ b o, s'.g.V.heap b = some o → Visible hf s' b → ¬ Visible hf s b → b ≠ w.dst →
        ObjAt A s'.g.rd b o ∨ Y' b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd := by
  cases h with
  | get hg =>
    -- a get changes no writer and makes nothing newly visible (`DisciplineS.ownGetV`)
    obtain ⟨hd₁, hD, hvb⟩ := hd.ownGetV hg
    obtain ⟨_, _, step⟩ := hg.step
    refine (PendStep.laidOff step.toPendStep hV).closeY fun b hb hbD hv hY' hX => ?_
    rcases hX with hX | ⟨w, hw, rfl⟩
    · exact exc_back hD hY hb hbD hv hY' (hvb b hv) hX
    · exact hd₁.pendingEdge.hidden w hw hv
  | prim step stQ consumed mine access mineTok hfTok idle =>
    exact OwnStepM.laidY (Ψ := Ψ) (Qm := Q) (.prim step.envPrim stQ consumed mine access mineTok hfTok idle) hd.toB hV hY
  | alloc step consumed mine others mineTok hfTok reads stQ marks idle pend =>
    by_cases hr : ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
        ObjAt A s'.g.rd x o ∧ ZeroPadded s'.g.rd x o
    · exact OwnStepM.laidY (Ψ := Ψ) (Qm := Q) (.alloc step consumed mine others mineTok hfTok hr stQ marks idle pend)
        hd.toB hV hY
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
      have hdB := (hd.withRd rd₀).toB
      have hD : s'.g.D = s.g.D := hm.D_eq hdB.inv
      refine (step.laidNew hnew hV.present).closeY fun b hb hbD hv hY' hX => ?_
      rcases hX with hX | hX
      · rcases hm.visible_backB hdB hv with ⟨-, hv0⟩ | ⟨h0, -⟩
        · exact exc_back hD hY hb hbD hv hY' hv0 hX.1
        · have h0' : s.g.V.heap b = none := h0
          simp [h0'] at hX
      · exact hY' hX
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact OwnStepM.laidY (Ψ := Ψ) (Qm := Q) (.update step own priv consumed mine mineTok hfTok idle keeps) hd.toB hV hY
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact OwnStepM.laidY (Ψ := Ψ) (Qm := Q) (.thunk obj write isThunk shared notQ notD noStale reach view consumedEq
      producedEq consumed consumedHeld mine held publish ledger D dels raw resv marks writes objAt
      stutter mineTok hfTok idle pend) hd.toB hV hY
  | refx h => exact OwnStepM.laidY (Ψ := Ψ) (Qm := Q) (.refx h) hd.toB hV hY
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact OwnStepM.laidY (Ψ := Ψ) (Qm := Q) (.walk step others calls one mine mineTok hfTok c0 p0) hd.toB hV hY
  | check step rec _ mine _ _ _ =>
    have e := (step.check_frame rec).1
    have hVe : s'.g.V = s.g.V := by rw [e]
    have hrd : s'.g.rd = s.g.rd := by rw [e]
    refine laidY_of_back (by rw [hVe, hrd]; exact hV) (by rw [e]) hY fun b hv =>
      Visible.back_frame (Z := fun _ => False) (fun _ h => h.elim) (fun x _ => by rw [hVe])
        (fun y x => by rw [e]) (by rw [e]) (by rw [e]) (fun q => by rw [mine]; exact Nat.le_refl _) hv
  | land step hc hp access mine _ _ _ =>
    subst hp
    obtain ⟨s₂, hs, -, -, e⟩ := step.envStale
    have hl : s'.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s'.g.rd := by
      rw [e]; exact hs.laidOffAny hV
    exact laidY_of_back hl (CheckedLand.facts step).2.2.2.1 hY fun b hv =>
      CheckedLand.visible_back step access (by rw [mine]) hv
  | staleSkip step hc hp access mine _ _ _ =>
    subst hp
    exact laidY_of_back (step.envStale.laidOffAny hV) (StaleSkip.facts step).2.2.1 hY fun b hv =>
      StaleSkip.visible_back step access (by rw [mine]) hv
  | writerSettle step _ _ _ mine _ _ _ _ =>
    have hl : s'.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s'.g.rd := by
      obtain ⟨-, s₁, -, hinc, hV', hrd', -⟩ := step
      rw [hV', hrd']
      rcases hinc with ⟨hp, -⟩ | hss
      · exact hp.1.laid hV
      · exact hss.envStale.laidOffAny hV
    exact laidY_of_back hl (WriterSettle.facts step).2.2.2.1 hY fun b hv =>
      WriterSettle.visible_back step mine hv
  | writerLand step _ _ _ mine _ _ _ =>
    have hl : s'.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s'.g.rd := by
      obtain ⟨-, s₁, hcl, hV', hrd', -⟩ := step
      obtain ⟨s₂, hs, -, -, e⟩ := hcl.envStale
      rw [hV', hrd', e]; exact hs.laidOffAny hV
    exact laidY_of_back hl (WriterLand.facts step).2.2.2.1 hY fun b hv =>
      WriterLand.visible_back step mine hv
  | writer step own consumed _ _ mine _ _ mineTok hfTok idle _ =>
    -- the writers' records after the step, with no premise on the call's window
    -- (`DisciplineS.ownWriter_core`)
    have hhid : ∀ w ∈ s'.g.writers, ¬ Visible hf s' w.dst :=
      (hd.ownWriter_core step own consumed mine mineTok hfTok idle).1.hidden
    rcases PendStepX.ownShape hd step own mine with
      ⟨Z, hZ, -, hH, hL, hD, hmk, hmine, -⟩ | ⟨w, o, hmem, -, hpend, -, hVe, hrd, -, hD, -, ho, hobj, -⟩
    · have hZh : ∀ z, Z z → ¬ Visible hf s' z := fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hZ z hz; exact hhid w hw
      refine (PendStep.laidOff step.toPendStep hV).closeY fun b hb hbD hv hY' hX => ?_
      rcases hX with hX | ⟨w, hw, rfl⟩
      · exact exc_back hD hY hb hbD hv hY' (Visible.back_frame hZh hH hL hD hmk hmine hv) hX
      · exact hhid w hw hv
    · have hl : s'.g.V.LaidOff A (fun b => (b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) ∧
          ¬ (Visible hf s' b ∧ ¬ Visible hf s b ∧ ¬ Y' b)) s'.g.rd := by
        refine AllocView.LaidOff.cut (by rw [hVe, hrd]; exact hV) fun b o' hb ⟨hv, hnv, hY'⟩ => ?_
        by_cases e : b = w.dst
        · subst e; rw [hVe, ho] at hb; cases hb; rw [hrd]; exact hobj
        · exact (hfin w hmem hpend b o' hb hv hnv e).resolve_right hY'
      refine hl.closeY fun b hb hbD hv hY' hX => ?_
      by_cases hv0 : Visible hf s b
      · exact exc_back hD hY hb hbD hv hY' hv0 hX.1
      · exact hX.2 ⟨hv, hv0, hY'⟩

end OwnStepSLaid

section OwnRelLaid

variable {hf : Nat → Nat}

/-- **What the call sees after a count write it saw before**: a step
after which each object was there before with its body, persistent only if
it was and shared only if it was, keeping the `stale` entries, the deletion
list and the markings, and giving the call no reference. -/
theorem Visible.back_body {s s' : RunState}
    (hH : ∀ x o', s'.g.V.heap x = some o' → ∃ o, s.g.V.heap x = some o ∧ o'.2 = o.2 ∧
      (o'.1.rc = 0 → o.1.rc = 0) ∧ (isUnshared o'.1.rc = false → isUnshared o.1.rc = false))
    (hL : ∀ y x, s'.g.L.count (.stale y x) = s.g.L.count (.stale y x))
    (hD : s'.g.D = s.g.D) (hm : s'.g.marks = s.g.marks) (hmine : ∀ q, s'.mine q ≤ s.mine q)
    {b : Nat} (hb : Visible hf s' b) : Visible hf s b := by
  induction hb with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o', ho', hu, hmk⟩, hrD⟩
    · exact .root (.inl (by have := hmine r; omega))
    · obtain ⟨o, ho, -, h0, hu'⟩ := hH r o' ho'
      refine .root (.inr ⟨⟨o, ho, hu' hu, ?_⟩, by rw [← hD]; exact hrD⟩)
      rcases hmk with h | h
      · exact .inl (h0 h)
      · refine .inr fun h' => h ?_
        unfold GState.Marked at h' ⊢; rw [hm]; exact h'
  | @edge y z o' _ ho' hlt hP ih =>
    obtain ⟨o, ho, e, -⟩ := hH y o' ho'
    exact .edge ih ho (by rw [← hL, ← e]; exact hlt) hP

/-- **The call's release steps keep the layout**, its exceptions widened by
`Y` before and `Y'` after: a check only parks one of the call's
references (`OwnRel.check_eq`); a nonfinal landing writes the target's
count, shared before and after; the final landing is the call's whole
drop from the state with the record's reference returned
(`OwnRel.final_ownStepS`, `OwnStepS.laidY`), the returned reference to a
shared object the call saw (the record's target is no marking's,
`pendPublic`). -/
theorem OwnRel.laidY {tid : Nat} {W : List Nat} {act : RelAct} {c p : Nat → Nat} {Q P : Nat → Prop}
    {s s' : RunState} (h : OwnRel A tid hf W act c p s s') (hd : DisciplineS Q P hf W s)
    {Y Y' : Nat → Prop}
    (hV : s.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s.g.rd)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b)
    (hnew : ∀ b o, s.g.V.heap b = none → s'.g.V.heap b = some o → ObjAt A s'.g.rd b o ∨ Y' b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd := by
  cases act with
  | check a rcT =>
    have e := h.check_eq
    subst e
    refine laidY_of_back (s := s) hV rfl hY fun b hv => ?_
    refine Visible.back_frame (s := s) (Z := fun _ => False) ?_ ?_ ?_ ?_ ?_ ?_ hv
    · exact fun _ h => h.elim
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · rfl
    · rfl
    · exact fun q => Nat.sub_le _ _
  | commit a =>
    cases h with
    | @commit _ _ _ o hrec heldA notD obj lo hi word apart update held L D dels raw resv marks pend
        mine =>
    obtain ⟨o₁, ho₁, hV', hw, hbt⟩ := update
    rw [obj] at ho₁; cases ho₁
    have hinc : RcUpdate (fun _ => o.1.rc + 1) a s.g.V s.g.rd s'.g.V s'.g.rd := ⟨o, obj, hV', hw, hbt⟩
    have hl : s'.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s'.g.rd := by
      refine hV.rcUpdate hinc fun _ _ _ => ⟨?_, ?_⟩
      · have : Layout.intMin ≤ Layout.rcStuckSt := by decide
        omega
      · have : (0 : Int) ≤ Layout.intMax := by decide
        omega
    refine laidY_of_back hl D hY fun b hv => Visible.back_body (fun x o' hx => ?_)
      (fun y x => by rw [L]) D marks (fun q => by rw [mine]; exact Nat.le_refl _) hv
    rw [hV'] at hx
    simp only [LeanHeap.setRc] at hx
    split at hx
    · next e =>
      subst e; rw [obj] at hx; cases hx
      refine ⟨o, obj, rfl, fun h0 => absurd h0 (by show o.1.rc + 1 ≠ 0; omega), fun _ => ?_⟩
      unfold isUnshared; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have : Layout.rcStuckSt < 0 := by decide
      omega
    · exact ⟨o', hx, rfl, id, id⟩
  | final a =>
    have hrec := h.final_rec
    have hpend : s'.g.pend = s.g.pend.erase (.release tid a) := by
      cases h with
      | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact pend
    obtain ⟨o, obj, hrc⟩ : ∃ o, s.g.V.heap a = some o ∧ o.1.rc = -1 := by
      cases h with
      | final _ obj rc => exact ⟨_, obj, rc⟩
    have hshared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false :=
      ⟨o, obj, by rw [hrc]; decide⟩
    have hd' := hd.unpark hrec hshared
    have hst := h.final_ownStepS (Ψ := []) (Q₀ := Q) hd
    have hpa : 1 ≤ s.g.pendHeld a := by
      have := GState.pendHeld_erase_release hrec a; simp [single] at this; omega
    have hheld : 1 ≤ s.g.held a := by have := hd.committed a; omega
    have haD : a ∉ s.g.D := (hd.inv.1.held_live hheld).1
    have hnm : ¬ s.g.Marked a := (hd.pendPublic a (.root (.inl hpa))).1
    have hva : Visible hf s a := .root (.inr ⟨⟨o, obj, by rw [hrc]; decide, .inr hnm⟩, haD⟩)
    have hback : ∀ b, Visible hf ⟨{ s.g with pend := s.g.pend.erase (.release tid a) },
        fun q => s.mine q + single a q, s.mineTok, s.hfTok, s.callWin⟩ b → Visible hf s b := fun b hb =>
      hb.trans_roots fun r hr => by
        rcases hr with hr | hr
        · by_cases e : r = a
          · subst e; exact hva
          · exact .root (.inl (by simp only [single, e, ↓reduceIte, Nat.add_zero] at hr; exact hr))
        · exact .root (.inr hr)
    refine OwnStepS.laidY hst hd' (fun _ h => h) (fun _ hq hn => absurd hq hn)
      (hV.mono fun b hb => ?_) hY hnew ?_
    · rcases hb with hb | hb | hb
      · exact .inl hb
      · exact .inr (.inl fun hu => hb (hback b hu))
      · exact .inr (.inr hb)
    · intro w hw hp
      exfalso
      have hw' : PendingOp.writer w ∈ s.g.pend.erase (.release tid a) := hw
      have hp' : s'.g.pend = (s.g.pend.erase (.release tid a)).erase (.writer w) := hp
      rw [hpend] at hp'
      have hl := congrArg List.length hp'
      rw [List.length_erase_of_mem hw'] at hl
      have := List.length_pos_of_mem hw'
      omega

end OwnRelLaid

section OwnELaid

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **The layout across the call's own edge** (`OwnE_R`), its exceptions
widened by `Y` before and `Y'` after: an ordinary own step
(`OwnStepS.laidY`) or a release step (`OwnRel.laidY`). The premises `hnew`
and `hfin` are `OwnStepS.laidY`'s (see there): `hnew` the only one that
newly visible fresh objects are encoded, `hfin` that a writer's finish
encodes what it makes newly visible but its destination, which the proof
discharges from `PendStepX.finish`'s own `ObjAt` premise. The decimal path
discharges `hnew` from `OwnStepS.alloc`'s reads (and `DecPrivForm`'s
`ObjAt` clause), the fill destination in `Y'`, and `hfin` through the scalar
fill argument (`PendStepX.finish_scalar_newVisible`). `hQ₀` and `hM` are
`SeqR.own_disc`'s: the discipline after the step hides the writers'
destinations. -/
theorem OwnE_R.laidY {W : List Nat} {φ φ' : PhaseR} {c p : Nat → Nat} {s s' : RunState}
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') (hd : DisciplineS Q P hf W s)
    (hQ₀ : ∀ a, Q₀ a → Q a) (hM : ∀ a, Q a → ¬ Q₀ a → 0 < hf a)
    {Y Y' : Nat → Prop}
    (hV : s.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ Y b) s.g.rd)
    (hY : ∀ b, Y b → (s'.g.V.heap b).isSome → b ∉ s'.g.D → Visible hf s' b → Y' b)
    (hnew : ∀ b o, s.g.V.heap b = none → s'.g.V.heap b = some o → ObjAt A s'.g.rd b o ∨ Y' b)
    (hfin : ∀ w, .writer w ∈ s.g.pend → s'.g.pend = s.g.pend.erase (.writer w) →
      ∀ b o, s'.g.V.heap b = some o → Visible hf s' b → ¬ Visible hf s b → b ≠ w.dst →
        ObjAt A s'.g.rd b o ∨ Y' b) :
    s'.g.V.LaidOff A (fun b => b ∈ s'.g.D ∨ ¬ Visible hf s' b ∨ Y' b) s'.g.rd := by
  rcases hown with ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩
  · exact OwnStepS.laidY hs hd hQ₀ hM hV hY hnew hfin
  · exact hr.laidY hd hV hY hnew
  · exact hr.laidY hd hV hY hnew
  · exact hr.laidY hd hV hY hnew

/-- A writer's record replaced keeps the count of every operation that is
no writer. -/
theorem count_mapWriter_of_not_writer {w w' : EdgeWriter} {x : PendingOp}
    (hx : ∀ v, x ≠ .writer v) : ∀ P : List PendingOp, (mapWriter w w' P).count x = P.count x
  | [] => rfl
  | y :: P => by
    have ih := count_mapWriter_of_not_writer (w := w) (w' := w') hx P
    simp only [mapWriter, List.map_cons, List.count_cons] at ih ⊢
    rw [ih]
    by_cases hy : y = .writer w
    · subst hy
      have h1 : (PendingOp.writer w' == x) = false := beq_eq_false_iff_ne.mpr fun e => hx w' e.symm
      have h2 : (PendingOp.writer w == x) = false := beq_eq_false_iff_ne.mpr fun e => hx w e.symm
      simp [h1, h2]
    · simp [hy]

/-- **A finish of the call's own edge**: an own edge after which the
operations in flight are those before less a writer's is that writer's
finish (`OwnStepS.writer` over `PendStepX.finish`). It keeps the view, the
ledger, the deletion list and the markings, returns the writer's parked
references to the call, and the writer's destination is one of the call's
own (`w.dst ∈ W`, not a destination the call takes over at the step). -/
theorem OwnE_R.finish_facts {W : List Nat} {φ φ' : PhaseR} {c p : Nat → Nat}
    {s s' : RunState} (hd : DisciplineS Q P hf W s)
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') {w : EdgeWriter}
    (hw : .writer w ∈ s.g.pend) (hrec : s'.g.pend = s.g.pend.erase (.writer w)) :
    s'.g.V = s.g.V ∧ s'.g.L = s.g.L ∧ s'.g.D = s.g.D ∧ s'.g.marks = s.g.marks ∧
      (∀ q, s'.mine q = s.mine q + w.parked q) ∧ w.dst ∈ W := by
  have hcnt : s'.g.pend.count (.writer w) + 1 = s.g.pend.count (.writer w) := by
    rw [hrec, List.count_erase_self]; have := List.count_pos_iff.mpr hw; omega
  have hlen : s'.g.pend.length + 1 = s.g.pend.length := by
    rw [hrec, List.length_erase_of_mem hw]; have := List.length_pos_of_mem hw; omega
  have noeq : s'.g.pend = s.g.pend → False := fun e => by rw [e] at hlen; omega
  have noerase : ∀ op, (∀ w', op ≠ .writer w') → s'.g.pend = s.g.pend.erase op → False :=
    fun op hop' e => by
      have h1 : (op == PendingOp.writer w) = false := beq_eq_false_iff_ne.mpr (hop' w)
      rw [e, List.count_erase, h1] at hcnt; simp at hcnt
  rcases hown with ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨a, _, _, -, -, hr | hr⟩
  · change OwnStepS A Ψ Q₀ Q tid _ hf c p s s' at hs
    cases hs with
    | prim step => exact (noeq step.envPrim.2.2.2.2.2.2.2.2).elim
    | alloc _ _ _ _ _ _ _ _ _ _ pend => exact (noeq pend).elim
    | update step own priv consumed mine mineTok hfTok idle keeps =>
      exact (noeq ((OwnStepM.update (Ψ := Ψ) (Qm := Q) step own priv consumed mine mineTok hfTok
        idle keeps).pend_eq hd.inv)).elim
    | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact (noeq pend).elim
    | refx h => exact (noeq ((OwnStepM.refx (Ψ := Ψ) (Qm := Q) h).pend_eq hd.inv)).elim
    | walk step others calls one mine mineTok hfTok c0 p0 =>
      exact (noeq ((OwnStepM.walk (Ψ := Ψ) (Qm := Q) step others calls one mine mineTok hfTok c0
        p0).pend_eq hd.inv)).elim
    | check _ rec => rw [rec, List.length_cons] at hlen; omega
    | land step => exact (noerase _ (fun _ e => by cases e) step.pend).elim
    | staleSkip step => exact (noeq step.pend).elim
    | get g =>
      rcases g.phase with ⟨-, -, -, l, e, -⟩ | ⟨-, -, -, l, b, b', -, -, e, -⟩ | ⟨-, -, -, l, -, e, -⟩
      · rw [e, List.length_cons] at hlen; omega
      · rw [e, List.length_map] at hlen; omega
      · exact (noerase _ (fun _ e => by cases e) e).elim
    | writerSettle step =>
      have := (WriterSettle.facts step).2.2.2.2.2.2.2.2.2
      rw [this, List.length_map] at hlen; omega
    | @writerLand w₀ a₀ k₀ step =>
      have hsc := WriterLand.staleCheck_mem step
      have e := (WriterLand.facts step).2.2.2.2.2.2.2.2.2
      have h1 : s'.g.pend.count (.staleCheck tid a₀) = s.g.pend.count (.staleCheck tid a₀) := by
        rw [hrec, List.count_erase]; simp
      rw [e, count_mapWriter_of_not_writer (fun _ e => by cases e), List.count_erase_self] at h1
      have := List.count_pos_iff.mpr hsc; omega
    | writer step own _ _ _ mine =>
      rcases PendStepX.ownShape hd step own mine with
        ⟨-, -, -, -, -, -, -, -, hl⟩ | ⟨w₀, o, hmem, hW, hpend, -, hVe, -, hL, hD, hmk, -, -, hmine⟩
      · omega
      · have e : w₀ = w := Classical.byContradiction fun hne => by
          have h1 : (PendingOp.writer w₀ == PendingOp.writer w) = false :=
            beq_eq_false_iff_ne.mpr fun e => hne (PendingOp.writer.inj e)
          rw [hpend, List.count_erase, h1] at hcnt; simp at hcnt
        subst e
        exact ⟨hVe, hL, hD, hmk, hmine, hW⟩
  · have e := hr.check_eq; subst e; (simp at hlen) <;> omega
  · exact (noerase (.release tid a) (fun _ e => by cases e) (by cases hr with
      | commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact pend)).elim
  · exact (noerase (.release tid a) (fun _ e => by cases e) (by cases hr with
      | final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pend => exact pend)).elim

/-- **The call's finished writer is its own**: an own edge whose
operations in flight are those before less a writer's finishes a writer
whose destination is in `W` (`OwnE_R.finish_facts`). -/
theorem OwnE_R.finish_dst {W : List Nat} {φ φ' : PhaseR} {c p : Nat → Nat}
    {s s' : RunState} (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ')
    (hd : DisciplineS Q P hf W s) {w : EdgeWriter}
    (hw : .writer w ∈ s.g.pend) (hrec : s'.g.pend = s.g.pend.erase (.writer w)) : w.dst ∈ W :=
  (OwnE_R.finish_facts hd hown hw hrec).2.2.2.2.2

/-- **The scalar fill argument**: an own edge after which the operations
in flight are those before less a scalar fill's writer (its argument a
scalar, `w.op = .fill v`) is that writer's finish, and it makes only the
writer's destination newly visible. The finish returns the references the
writer parks to the call, and a scalar fill parks only its destination
(`EdgeWriter.parked_scalar`); the view, the ledger, the deletion list and
the markings are kept; and every slot of the destination holds the scalar
argument (`EdgeWriter.WF.fill`), so the destination owns nothing. The
decimal path discharges `OwnE_R.laidY`'s `hfin` through it, vacuously off
the destination; the destination itself is encoded by `PendStepX.finish`'s
own `ObjAt` premise. -/
theorem PendStepX.finish_scalar_newVisible {W : List Nat} {φ φ' : PhaseR} {c p : Nat → Nat}
    {s s' : RunState} (hd : DisciplineS Q P hf W s)
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') {w : EdgeWriter}
    (hw : .writer w ∈ s.g.pend) (hrec : s'.g.pend = s.g.pend.erase (.writer w)) {v : Nat}
    (hop : w.op = .fill v) (hv : IsScalar v) :
    ∀ b, Visible hf s' b → ¬ Visible hf s b → b = w.dst := by
  obtain ⟨hVe, hL, hD, hmk, hmine, -⟩ := OwnE_R.finish_facts hd hown hw hrec
  -- every slot of the destination holds the scalar argument
  have hwm : w ∈ s.g.writers := List.mem_filterMap.2 ⟨_, hw, rfl⟩
  have hwf := hd.pendingEdge.wf w hwm
  obtain ⟨hdr, cap, xs, hbody, hxl, -, -⟩ := hwf.body
  have hall : ∀ x ∈ xs, x = v := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := hwf.fill v hop k (hxl ▸ hk)
    unfold GState.slotWord at this
    rw [hbody] at this
    simpa [ObjBody.elems, hk] using this
  have h0 : ∀ z, (ObjBody.array cap xs).refs.count z = 0 := fun z =>
    List.count_eq_zero.mpr fun hm => by
      simp only [ObjBody.refs, ObjBody.fields, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not] at hm
      exact hm.2 (hall _ hm.1 ▸ hv)
  intro b hb hnb
  suffices h : Visible hf s b ∨ b = w.dst from h.resolve_left hnb
  clear hnb
  induction hb with
  | @root r hr =>
    rcases hr with hr | ⟨⟨o', ho', hu, hmr⟩, hrD⟩
    · rw [hmine r] at hr
      by_cases e : r = w.dst
      · exact .inr e
      · rw [EdgeWriter.parked_scalar hop hv e] at hr
        exact .inl (.root (.inl (by omega)))
    · refine .inl (.root (.inr ⟨⟨o', by rw [← hVe]; exact ho', hu, hmr.imp_right fun h h' => h ?_⟩,
        by rw [← hD]; exact hrD⟩))
      unfold GState.Marked at h' ⊢; rw [hmk]; exact h'
  | @edge y z o' _ ho' hlt hP ih =>
    rcases ih with ih | e
    · exact .inl (.edge ih (by rw [← hVe]; exact ho') (by rw [← hL]; exact hlt) hP)
    · subst e
      rw [hVe, hbody] at ho'; cases ho'
      have h1 : ((hdr, ObjBody.array cap xs) : Obj).2.refs.count z = 0 := h0 z
      omega

end OwnELaid

/-! ## The storage tokens across the call's own edges -/

section OwnETokens

variable {Ψ : RetPolicy} {Q₀ Q P : Nat → Prop} {tid : Nat} {hf : Nat → Nat}

/-- **An `EnvStepP` image keeps the storage tokens**: a step that is, up to
what the tokens do not read (the operations in flight, the references, the
ledger), an `EnvStepP` step to `g₂` keeping its tokens and pending blocks,
keeps them well formed (`EnvStepP.tokens`). -/
theorem GState.TokensOK.of_envStepP {X : Nat → Prop} {c p : Nat → Nat} {g g₂ g' : GState}
    (h : EnvStepP A [] (fun _ => False) (fun _ => True) (fun _ => 0) c p g g₂) (hV : g.V.LaidOff A X g.rd)
    (ht : g.TokensOK) (hraw : g'.raw = g₂.raw) (hresv : g'.resv = g₂.resv)
    (hp : g'.V.pending = g₂.V.pending) : g'.TokensOK :=
  (EnvStepP.tokens h hV ht).keep hraw hresv hp

/-- **The call's legacy own step keeps the storage tokens**, in bytes that
lay out the view off any exceptions (`OwnStepM.tokens` at a general `X`). -/
theorem OwnStepM.tokensX {Qm Q' : Nat → Prop} {c p : Nat → Nat} {s s' : RunState} {X : Nat → Prop}
    (h : OwnStepM A Ψ Q' Qm hf c p s s') (hV : s.g.V.LaidOff A X s.g.rd) (ht : s.g.TokensOK) :
    s'.g.TokensOK := by
  cases h with
  | prim hp => exact ht.keep hp.store.1 hp.store.2 (hp.1.pending_eq hV)
  | alloc ha => exact ha.tokens hV ht
  | update hu => exact ht.keep hu.raw hu.resv (by rw [hu.view])
  | thunk _ _ _ _ _ _ _ _ view _ _ _ _ _ _ _ _ _ _ raw resv =>
    exact ht.keep raw resv (by rw [view])
  | refx hrefx =>
    obtain ⟨_, _, _, _, _, _, _, view, _, _, _, _, _, _, _, _, _, raw, resv, _, _, _, _, _, _, _,
        _, _⟩ := hrefx
    exact ht.keep raw resv (by rw [view])
  | walk step =>
    obtain ⟨N, hW⟩ := step.writes
    exact ht.keep step.kept.2.2.1 step.kept.2.2.2 (by rw [hW.2.2.1.1])

/-- **The call's own step keeps the storage tokens**, in bytes that lay
out the view off any exceptions: its legacy arms as `OwnStepM.tokensX`, an
adoption as `AllocStep.tokens`, a check's record only an operation in
flight, and the counting arms (a checked landing, a stale skip, a writer's
step, settling or landing) `EnvStepP` steps up to the operations in flight
and the references (`GState.TokensOK.of_envStepP`). -/
theorem OwnStepS.tokens {cw : Nat → Prop} [DecidablePred cw] {c p : Nat → Nat} {s s' : RunState}
    {X : Nat → Prop} (h : OwnStepS A Ψ Q₀ Q tid cw hf c p s s')
    (hV : s.g.V.LaidOff A X s.g.rd) (ht : s.g.TokensOK) : s'.g.TokensOK := by
  cases h with
  | prim step => exact ht.keep step.envPrim.store.1 step.envPrim.store.2 (step.envPrim.1.pending_eq hV)
  | alloc step => exact step.tokens hV ht
  | update step own priv consumed mine mineTok hfTok idle keeps =>
    exact OwnStepM.tokensX (Ψ := Ψ) (Qm := Q)
      (.update step own priv consumed mine mineTok hfTok idle keeps) hV ht
  | thunk obj write isThunk shared notQ notD noStale reach view consumedEq producedEq consumed
      consumedHeld mine held publish ledger D dels raw resv marks writes objAt stutter mineTok hfTok
      idle pend =>
    exact ht.keep raw resv (by rw [view])
  | refx h => exact OwnStepM.tokensX (Ψ := Ψ) (Qm := Q) (.refx h) hV ht
  | walk step others calls one mine mineTok hfTok c0 p0 =>
    exact OwnStepM.tokensX (Ψ := Ψ) (Qm := Q) (.walk step others calls one mine mineTok hfTok c0 p0)
      hV ht
  | check step rec =>
    have e := (step.check_frame rec).1
    exact ht.keep (by rw [e]) (by rw [e]) (by rw [e])
  | land step =>
    obtain ⟨s₂, hs, -, -, e⟩ := step.envStale
    exact GState.TokensOK.of_envStepP (.stale hs) hV ht (by rw [e]) (by rw [e]) (by rw [e])
  | staleSkip step => exact GState.TokensOK.of_envStepP (.stale step.envStale) hV ht rfl rfl rfl
  | writer step =>
    exact GState.TokensOK.of_envStepP (.pending step.toPendStep fun _ _ _ _ _ _ => trivial) hV ht
      rfl rfl rfl
  | writerSettle step => exact GState.TokensOK.of_envStepP step.envStepP hV ht rfl rfl rfl
  | writerLand step =>
    obtain ⟨-, s₁, hcl, hV', -, -, -, -, -, hraw, hresv, -⟩ := step
    obtain ⟨s₂, hs, -, -, e⟩ := hcl.envStale
    exact GState.TokensOK.of_envStepP (.stale hs) hV ht (by rw [hraw, e]) (by rw [hresv, e])
      (by rw [hV', e])
  | get g =>
    obtain ⟨_, _, step⟩ := g.step
    exact GState.TokensOK.of_envStepP (.pending step.toPendStep fun _ _ _ _ _ _ => trivial) hV ht
      rfl rfl rfl

/-- **The call's own edge keeps the storage tokens** (`OwnE_R`), in bytes
that lay out the view off any exceptions: an ordinary own step
(`OwnStepS.tokens`); a release check, which changes only the operations in
flight and the call's references (`OwnRel.check_eq`); a nonfinal landing,
a count write; the final landing, the call's whole drop from the state with
the record's reference returned (`OwnRel.final_ownStepS`), whose bytes,
tokens and pending blocks are the state's. -/
theorem OwnE_R.tokens {W : List Nat} {φ φ' : PhaseR} {c p : Nat → Nat} {s s' : RunState}
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') (hd : DisciplineS Q P hf W s)
    {X : Nat → Prop} (hV : s.g.V.LaidOff A X s.g.rd) (ht : s.g.TokensOK) : s'.g.TokensOK := by
  rcases hown with ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩
  · exact OwnStepS.tokens hs hV ht
  · have e := hr.check_eq; subst e; exact ht
  · cases hr with
    | commit _ _ _ _ _ _ _ _ update _ _ _ _ raw resv =>
      obtain ⟨_, _, hV', -⟩ := update
      exact ht.keep raw resv (by rw [hV'])
  · exact OwnStepS.tokens (hr.final_ownStepS (Ψ := []) (Q₀ := Q) hd) hV ht

end OwnETokens

/-! ### The call's fresh objects -/

section OwnFresh

variable {Ψ : RetPolicy} {hf : Nat → Nat}

/-- A layout after a step, its exceptions only objects present before it,
encodes every object fresh at the step. -/
theorem AllocView.LaidOff.fresh {V V' : AllocView} {rd : ByteReader} {X : Nat → Prop}
    (hl : V'.LaidOff A (fun b => X b ∧ (V.heap b).isSome) rd) {b : Nat} {o : Obj}
    (h0 : V.heap b = none) (h1 : V'.heap b = some o) : ObjAt A rd b o :=
  hl.1.1 b o h1 fun ⟨_, h⟩ => by simp [h0] at h

/-- **The call's own step encodes its fresh objects**, but for an adoption
whose reads leave its size word ahead (`OwnStepS.alloc`'s second branch).
Each arm but the allocator's and the marking's keeps the layout of the
objects present before it whatever the exceptions (their `laid` lemmas on
`LaidOff.present`), so a fresh object is no exception; the marking writes
counts only, the allocator's reads are its own contract, and a check, a
writer's start, store or finish create nothing. -/
theorem OwnStepS.fresh {Q₀ Q P : Nat → Prop} {tid : Nat} {W : List Nat} {c p : Nat → Nat}
    {s s' : RunState}
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hd : DisciplineS Q P hf W s) {X : Nat → Prop} (hV : s.g.V.LaidOff A X s.g.rd) :
    ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
      ObjAt A s'.g.rd x o ∨
        AllocStep A c p s.g s'.g ∧ s'.g.marks = s.g.marks ∧ ∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt s'.g.rd (x + Layout.offSize) n) ∧
          WritesOnly rd₀ s'.g.rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o := by
  intro x o h0 h1
  cases h with
  | get g => rw [g.heap_none h0] at h1; cases h1
  | prim step => exact .inl ((step.envPrim.1.laid hV.present).fresh h0 h1)
  | alloc step _ _ _ _ _ reads _ marks =>
    rcases reads x o h0 h1 with hr | hr
    · exact .inl hr.1
    · exact .inr ⟨step, marks, hr⟩
  | update step =>
    refine .inl (AllocView.LaidOff.fresh (V := s.g.V) (X := X) ?_ h0 h1)
    rw [step.view]; exact hV.present.setObj step.obj step.act.extent step.writes fun _ => step.objAt
  | thunk obj write _ _ _ _ _ _ view _ _ _ _ _ _ _ _ _ _ _ _ _ writes objAt =>
    refine .inl (AllocView.LaidOff.fresh (V := s.g.V) (X := X) ?_ h0 h1)
    rw [view]; exact hV.present.slotWrite obj (SlotWrite.extent write) writes objAt
  | refx hrefx =>
    obtain ⟨obj, write, _, _, _, _, _, view, _, _, _, _, _, _, _, _, _, _, _, _, writes, objAt,
        _, _, _, _, _, _⟩ := hrefx
    refine .inl (AllocView.LaidOff.fresh (V := s.g.V) (X := X) ?_ h0 h1)
    rw [view]; exact hV.present.slotWrite obj (SlotWrite.extent write) writes objAt
  | walk step =>
    obtain ⟨N, hW⟩ := step.writes
    have := congrFun (congrArg AllocView.heap hW.2.2.1.1) x
    rw [h1] at this
    simp only [LeanHeap.markRc, h0] at this
    split at this <;> simp at this
  | check step rec =>
    have e := (step.check_frame rec).1
    have hVe : s'.g.V = s.g.V := by rw [e]
    rw [hVe, h0] at h1; cases h1
  | land step hc hp =>
    subst hp
    obtain ⟨s₂, hs, -, -, e⟩ := step.envStale
    refine .inl (AllocView.LaidOff.fresh (V := s.g.V) (X := X) ?_ h0 h1)
    rw [e]; exact hs.laidOffAny hV.present
  | staleSkip step hc hp =>
    subst hp
    exact .inl ((step.envStale.laidOffAny hV.present).fresh h0 h1)
  | writerSettle step =>
    refine .inl (AllocView.LaidOff.fresh (V := s.g.V) (X := X) ?_ h0 h1)
    obtain ⟨-, s₁, -, hinc, hV', hrd', -⟩ := step
    rw [hV', hrd']
    rcases hinc with ⟨hp, -⟩ | hss
    · exact hp.1.laid hV.present
    · exact hss.envStale.laidOffAny hV.present
  | writerLand step =>
    refine .inl (AllocView.LaidOff.fresh (V := s.g.V) (X := X) ?_ h0 h1)
    obtain ⟨-, s₁, hcl, hV', hrd', -⟩ := step
    obtain ⟨s₂, hs, -, -, e⟩ := hcl.envStale
    rw [hV', hrd', e]; exact hs.laidOffAny hV.present
  | writer step own _ _ _ mine =>
    rcases PendStepX.ownShape hd step own mine with
      ⟨Z, -, hZs, hH, -⟩ | ⟨w, o', -, -, -, -, hVe, -⟩
    · have hz : ¬ Z x := fun hz => by have := hZs x hz; simp [h0] at this
      rw [hH x hz, h0] at h1; cases h1
    · rw [hVe, h0] at h1; cases h1

/-- **The call's own edge encodes its fresh objects**, but for an
adoption whose reads leave its size word ahead: exactly `OwnStepS.alloc`'s
`reads` disjunction (its first branch's `ZeroPadded` dropped), the exempt branch with the
allocator's step and the idle phases: it comes from an ordinary own step's
adoption only, the final landing producing nothing (`AllocStep.adopt_new`). An ordinary
own step is `OwnStepS.fresh`'s; a check opened keeps the state but for a
parked reference; a nonfinal landing writes a count; the final landing is
an own step from the state with the record's reference returned
(`OwnRel.final_ownStepS`), whose heap is the state's. -/
theorem OwnE_R.fresh {Q₀ Q P : Nat → Prop} {tid : Nat} {W : List Nat} {φ φ' : PhaseR}
    {c p : Nat → Nat} {s s' : RunState}
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') (hd : DisciplineS Q P hf W s)
    {X : Nat → Prop} (hV : s.g.V.LaidOff A X s.g.rd) :
    ∀ x o, s.g.V.heap x = none → s'.g.V.heap x = some o →
      ObjAt A s'.g.rd x o ∨
        AllocStep A c p s.g s'.g ∧ φ = .idle ∧ φ' = .idle ∧ s'.g.marks = s.g.marks ∧ ∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt s'.g.rd (x + Layout.offSize) n) ∧
          WritesOnly rd₀ s'.g.rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o := by
  rcases hown with ⟨hφ, hφ', hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩
  · intro x o h0 h1
    rcases OwnStepS.fresh hs hd hV x o h0 h1 with h | ⟨ha, h⟩
    · exact .inl h
    · exact .inr ⟨ha, hφ, hφ', h⟩
  · intro x o h0 h1
    have e := hr.check_eq
    subst e
    rw [h0] at h1; cases h1
  · intro x o h0 h1
    cases hr with
    | @commit _ _ _ o₀ hrec heldA notD obj lo hi word apart update =>
    obtain ⟨o₁, -, hV', -⟩ := update
    rw [hV'] at h1
    simp only [LeanHeap.setRc] at h1
    split at h1
    · next e => subst e; rw [obj] at h0; cases h0
    · rw [h0] at h1; cases h1
  · rename_i a _ _
    intro x o h0 h1
    have hrec := hr.final_rec
    obtain ⟨oa, obj, hrc⟩ : ∃ o, s.g.V.heap a = some o ∧ o.1.rc = -1 := by
      cases hr with
      | final _ obj rc => exact ⟨_, obj, rc⟩
    have hshared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false :=
      ⟨oa, obj, by rw [hrc]; decide⟩
    rcases OwnStepS.fresh (hr.final_ownStepS (Ψ := []) (Q₀ := Q) hd) (hd.unpark hrec hshared)
        (X := X) hV x o h0 h1 with h | ⟨hst, -⟩
    · exact .inl h
    · -- the final landing produces nothing, an adoption its object
      exfalso
      have hp := (hst.adopt_new h0 h1).2.2.1 x
      cases hr
      simp [single] at hp

/-- **The call's own step gives the call what it produces at a fresh
object**: the arms whose `mine` field is the update by `p` and `c`, or by
`p` alone with nothing consumed, or keeps it with nothing produced or
consumed; a check and a writer's start, store or finish create nothing. -/
theorem OwnStepS.mine_fresh {Q₀ Q P : Nat → Prop} {tid : Nat} {W : List Nat} {c p : Nat → Nat}
    {s s' : RunState}
    (h : OwnStepS A Ψ Q₀ Q tid (fun d => d ∈ W ∨ d ∈ s.g.callW W s'.g) hf c p s s')
    (hd : DisciplineS Q P hf W s) {x : Nat} {o : Obj} (h0 : s.g.V.heap x = none)
    (h1 : s'.g.V.heap x = some o) : s'.mine x = s.mine x + p x - c x := by
  cases h with
  | get g => rw [g.heap_none h0] at h1; cases h1
  | prim _ _ _ mine => rw [mine]
  | alloc _ _ mine => rw [mine]
  | update _ _ _ _ mine => rw [mine]
  | thunk _ _ _ _ _ _ _ _ _ _ _ _ _ mine => rw [mine]
  | refx hrefx => rw [hrefx.mine]
  | walk _ _ _ _ mine _ _ c0 p0 => subst c0 p0; rw [mine]; rfl
  | check step rec =>
    have e := (step.check_frame rec).1
    have hVe : s'.g.V = s.g.V := by rw [e]
    rw [hVe, h0] at h1; cases h1
  | land _ hc _ _ mine => subst hc; rw [mine]; rfl
  | staleSkip _ hc _ _ mine => subst hc; rw [mine]; rfl
  | writerSettle _ _ hc hp mine => subst hc hp; rw [mine]; rfl
  | writerLand _ _ hc hp mine => subst hc hp; rw [mine]; rfl
  | writer step own _ _ _ mine =>
    rcases PendStepX.ownShape hd step own mine with
      ⟨Z, -, hZs, hH, -⟩ | ⟨w, o', -, -, -, -, hVe, -⟩
    · have hz : ¬ Z x := fun hz => by have := hZs x hz; simp [h0] at this
      rw [hH x hz, h0] at h1; cases h1
    · rw [hVe, h0] at h1; cases h1

/-- **The call's own edge gives the call what it produces at a fresh
object** (`OwnStepS.mine_fresh`): a release's check or nonfinal landing
creates nothing, and the final landing's own step starts from the state
with the record's reference returned, the record's target present before
it and so not the fresh object. -/
theorem OwnE_R.mine_fresh {Q₀ Q P : Nat → Prop} {tid : Nat} {W : List Nat} {φ φ' : PhaseR}
    {c p : Nat → Nat} {s s' : RunState}
    (hown : OwnE_R A Ψ Q₀ Q tid hf W φ c p s s' φ') (hd : DisciplineS Q P hf W s)
    {x : Nat} {o : Obj} (h0 : s.g.V.heap x = none) (h1 : s'.g.V.heap x = some o) :
    s'.mine x = s.mine x + p x - c x := by
  rcases hown with ⟨-, -, hs⟩ | ⟨_, _, _, -, -, hr⟩ | ⟨_, _, _, -, -, hr | hr⟩
  · exact OwnStepS.mine_fresh hs hd h0 h1
  · have e := hr.check_eq
    subst e
    rw [h0] at h1; cases h1
  · cases hr with
    | @commit _ _ _ o₀ hrec heldA notD obj lo hi word apart update =>
    obtain ⟨o₁, -, hV', -⟩ := update
    rw [hV'] at h1
    simp only [LeanHeap.setRc] at h1
    split at h1
    · next e => subst e; rw [obj] at h0; cases h0
    · rw [h0] at h1; cases h1
  · rename_i a _ _
    have hrec := hr.final_rec
    obtain ⟨oa, obj, hrc⟩ : ∃ o, s.g.V.heap a = some o ∧ o.1.rc = -1 := by
      cases hr with
      | final _ obj rc => exact ⟨_, obj, rc⟩
    have hshared : ∃ o, s.g.V.heap a = some o ∧ isUnshared o.1.rc = false :=
      ⟨oa, obj, by rw [hrc]; decide⟩
    have hu := OwnStepS.mine_fresh (hr.final_ownStepS (Ψ := []) (Q₀ := Q) hd)
      (hd.unpark hrec hshared) (x := x) (o := o) h0 h1
    have hxa : x ≠ a := fun e => by subst e; rw [obj] at h0; cases h0
    simp only [single, hxa, ↓reduceIte, Nat.add_zero] at hu
    exact hu

end OwnFresh

/-- **Laid out but for exempt arrays** (`DecTraceOn.embed`'s fill
bracket): the state is laid out (`RunState.Laid`) except that each
address of `E` is exempt from being encoded. Each one is an empty array
whose bytes encoded it before a write confined to its size word. -/
def RunState.LaidE (A : AddrProfile) (hf : Nat → Nat) (E : List Nat) (s : RunState) : Prop :=
  s.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ b ∈ E) s.g.rd ∧
    ∀ x ∈ E, ∃ h cap rd₀, s.g.V.heap x = some (h, .array cap []) ∧
      WritesOnly rd₀ s.g.rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x (h, .array cap []) ∧
      ZeroPadded rd₀ x (h, .array cap [])

theorem RunState.LaidE.nil_iff {hf : Nat → Nat} {s : RunState} :
    s.LaidE A hf [] ↔ s.Laid A hf := by
  constructor
  · intro ⟨h, _⟩
    exact h.mono fun b hb => hb.elim .inl fun hb => hb.elim .inr fun hb => nomatch hb
  · intro h
    exact ⟨h.mono fun b hb => hb.elim .inl fun h => .inr (.inl h), fun x hx => nomatch hx⟩

/-! ## The fill bracket's exempt array -/

/-- **An exempt array's bytes carried along**: bytes agreeing over its
extent keep it an empty array written over only at its size word. -/
theorem exemptArray_transport {rd rd' : ByteReader} {x : Nat} {o : Obj}
    (hag : Agree rd rd' x o.extent)
    (h : ∃ rd₀, WritesOnly rd₀ rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o) :
    ∃ rd₀, WritesOnly rd₀ rd' (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o := by
  obtain ⟨rd₀, hw, hobj, hzp⟩ := h
  let rd₁ : ByteReader := fun y =>
    if x + Layout.offSize ≤ y ∧ y < x + Layout.offSize + 8 then rd₀ y else rd' y
  have hag₁ : Agree rd₀ rd₁ x o.extent := fun y h1 h2 => by
    simp only [rd₁]
    split
    · rfl
    · rename_i hn
      rw [hag y h1 h2, hw y (by omega)]
  refine ⟨rd₁, fun y hy => ?_, hobj.frame hag₁, fun objs sc he y h1 h2 => ?_⟩
  · simp only [rd₁]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · rw [hag₁ y (by omega) h2]; exact hzp objs sc he y h1 h2

/-! ## An object the call holds exclusively, across other threads' steps

Not trusted (docs/TRUST.md, *Not trusted*): a definition and lemmas, a
proof device. -/

section CallExcl

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf : Nat → Nat}

/-- **An object the call holds exclusively**: allocated at the
single-threaded count 1, its threads' one reference the call's, no ledger
entry about it but its `stale` ones of negative weight (so no object has
an owning edge to it, `CallExcl.unowned`), reserved by no marking. A proof
device: the fill destination between its adoption and its writer's start. -/
structure CallExcl (s : RunState) (d : Nat) : Prop where
  obj : ∃ o, s.g.V.heap d = some o ∧ o.1.rc = 1
  mine : s.mine d = 1
  held : s.g.held d = 1
  noNeg : ∀ x ∈ s.g.L, x.target = d → x.src.isSome ∨ 0 ≤ x.weight
  notRes : ¬ s.g.Reserved d

theorem CallExcl.notD {s : RunState} {d : Nat} (hx : CallExcl s d) (hinv : s.g.Inv) : d ∉ s.g.D :=
  (hinv.1.held_live (a := d) (Nat.le_of_eq hx.held.symm)).1

/-- No object has an owning edge to an exclusively held object: each slot
naming it is a `stale` one (`GlobalCount.refs_eq_stale`). -/
theorem CallExcl.unowned {s : RunState} {d : Nat} (hx : CallExcl s d) (hinv : s.g.Inv) :
    ∀ y oy, s.g.V.heap y = some oy → oy.2.refs.count d = s.g.L.count (.stale y d) := by
  obtain ⟨o, ho, hrc⟩ := hx.obj
  exact hinv.1.refs_eq_stale ho (hx.notD hinv) (n := 1) (by simp [hrc, rawCount])
    (Nat.le_of_eq hx.held.symm) hx.noNeg

theorem CallExcl.not_ownsEdge {s : RunState} {d : Nat} (hx : CallExcl s d) (hinv : s.g.Inv) (y : Nat) :
    ¬ s.g.OwnsEdge y d := fun ⟨o, ho, hlt⟩ => by
  rw [hx.unowned hinv y o ho] at hlt; omega

theorem CallExcl.callAccessible {s : RunState} {d : Nat} (hx : CallExcl s d) :
    CallAccessible hf s d :=
  .root (.inl (by have := hx.mine; omega))

theorem CallExcl.visible {s : RunState} {d : Nat} (hx : CallExcl s d) : Visible hf s d :=
  .root (.inl (by have := hx.mine; omega))

/-- **An operation in flight's step adds an `edgeInc` entry only for an
owning edge**: a store owing its word's increment, its lender's edge
(`PendStep.store`'s premise); no other step adds one. -/
theorem PendStep.edgeInc_new {c p : Nat → Nat} {s s' : GState} (h : PendStep A c p s s') {r b : Nat}
    (hlt : s.L.count (.edgeInc r b) < s'.L.count (.edgeInc r b)) : ∃ y, s.OwnsEdge y b := by
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | @store _ _ w _ _ _ a _ _ _ _ _ _ _ _ _ _ hL _ _ _ _ _ _ _ _ _ _ _ hlend =>
    rw [hL] at hlt
    split at hlt
    · next ho =>
      rw [List.count_append] at hlt
      by_cases e : InFlight.edgeInc w.dst a = .edgeInc r b
      · cases e
        obtain ⟨y, -, hy⟩ := hlend ho
        exact ⟨y, hy⟩
      · simp [e] at hlt
    · omega
  | @resolve _ _ w a o L₀ _ _ _ _ _ _ _ _ ho hr _ _ _ hi hperm hL =>
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨m, hm⟩, -⟩ := resolve_upd ho hr hi hperm hL
    rw [hm.count_eq, hperm.count_eq, List.count_append, List.count_append] at hlt
    simp only [List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hlt
    omega
  | finish _ _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | begin _ _ _ _ _ _ _ _ _ _ hL =>
    rw [hL, List.count_append, List.count_replicate] at hlt; simp at hlt
  | commit _ _ _ _ _ _ _ _ hperm hL =>
    rw [hL] at hlt
    rw [hperm.count_eq, List.count_append] at hlt; omega
  | getOpen _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | @getInc _ _ _ w _ _ hsc hpt =>
    by_cases hs : IsScalar w
    · rw [(hsc hs).2.2] at hlt; omega
    · obtain ⟨_, -, -, -, -, -, -, hL⟩ := hpt hs
      rw [hL, List.count_append, List.count_replicate] at hlt; simp at hlt
  | getCheck _ _ _ _ _ _ _ _ _ _ hL => rw [hL, List.count_append] at hlt; simp at hlt
  | getCommit _ _ _ _ _ _ _ _ _ hperm hL =>
    rw [hL] at hlt
    rw [hperm.count_eq, List.count_append] at hlt; omega
  | getSkip _ _ _ _ _ _ _ _ _ hL => rw [hL, List.count_append] at hlt; simp at hlt
  | getClose _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | relCheck _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | staleCheck _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | relCommit _ _ _ _ _ _ _ _ _ _ hL => rw [hL] at hlt; omega
  | relAbort _ _ _ _ _ hL => rw [hL] at hlt; omega
  | staleAbort _ _ _ _ hL => rw [hL] at hlt; omega

/-- **Another thread's step leaves an exclusively held object alone**: it
neither changes it (its heap entry, a byte of its storage) nor acquires a
reference to it. Each case of the access rule (`OtherStepP.access`) would
make it the other threads' to reach (`AccessibleS`, the call's writers'
parks the call's), which the thread-local discipline excludes for an
unshared object the call reaches (`DisciplineS.threadLocal`), or one a
marking reserves. -/
theorem OtherStepP.excl_frame {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q P hf c p s s') (hd : DisciplineS Q P hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    {d : Nat} (hx : CallExcl s d) : ¬ (s.g.Changed s'.g d ∨ 0 < p d) := by
  obtain ⟨o, ho, hrc⟩ := hx.obj
  have hu : isUnshared o.1.rc = true := by rw [hrc]; decide
  have htl := hd.threadLocalX d o (CallAccessibleR.of_call hx.callAccessible) ho hu
  have hX := s.g.callPark_le_pendHeld W
  intro hc
  rcases h.access d hc with h0 | ha | ⟨-, hda⟩ | ⟨-, hr⟩ | ⟨-, hpr⟩ | ⟨-, op, hop, hne, hro⟩
  · rw [ho] at h0; cases h0
  · exact htl.1 (ha.accessibleX hX)
  · exact htl.2 hda
  · exact hx.notRes hr
  · exact htl.1 (hpr.trans_roots fun r hr => .root (.inl (by
      have := hd.committed r; have := hX r; omega)))
  · exact htl.1 (GState.OpReach.accessibleX hd.pendWF hd.committed hop
      (fun w e hW => hne (e ▸ hkeep w hW)) (h.callLent_false hne) hro)

/-- `OtherStepP.excl_frame` for `OtherStepT`'s step. -/
theorem OtherStepT.excl_frame {W : List Nat} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    {d : Nat} (hx : CallExcl s d) : ¬ (s.g.Changed s'.g d ∨ 0 < p d) := by
  obtain ⟨o, ho, hrc⟩ := hx.obj
  have hu : isUnshared o.1.rc = true := by rw [hrc]; decide
  have htl := hd.threadLocalX d o (CallAccessibleR.of_call hx.callAccessible) ho hu
  have hX := s.g.callPark_le_pendHeld W
  intro hc
  rcases h.access d hc with h0 | ha | ⟨-, hda⟩ | ⟨-, hr⟩ | ⟨-, hpr⟩ | ⟨-, op, hop, hne, hro⟩
  · rw [ho] at h0; cases h0
  · exact htl.1 (ha.accessibleX hX)
  · exact htl.2 hda
  · exact hx.notRes hr
  · exact htl.1 (hpr.trans_roots fun r hr => .root (.inl (by
      have := hd.committed r; have := hX r; omega)))
  · exact htl.1 (GState.OpReach.accessibleX hd.pendWF hd.committed hop
      (fun w e hW => hne (e ▸ h.callWriters w hW))
      (Bool.eq_false_iff.mpr fun ht => hne (h.noCallLoan op ht)) hro)

/-- **Another thread's step keeps an object the call holds exclusively**:
its heap entry (`OtherStepP.excl_frame`), the call's reference and the
threads' (none consumed, none acquired), no marking reserving it (a new
reservation is of what the call does not see), and no undercounting entry
about it added: a step but an operation in flight's adds none about an
object it leaves at count 1 (`EnvStepP.negSrcless_back`, `EnvStale`'s); an
operation's step adds an acquisition only as a reference it produces
(none of it), a skip only at an untracked count, and an `edgeInc` only for
an owning edge (`PendStep.edgeInc_new`), of which there is none to it. -/
theorem OtherStepP.excl_keep {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q P hf c p s s') (hd : DisciplineS Q P hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    {d : Nat} (hx : CallExcl s d) : CallExcl s' d := by
  have hfr := h.excl_frame hd hkeep hx
  obtain ⟨o, ho, hrc⟩ := hx.obj
  have hheap : s'.g.V.heap d = s.g.V.heap d :=
    Classical.byContradiction fun hne => hfr (.inl (.inl hne))
  have ho' : s'.g.V.heap d = some o := by rw [hheap]; exact ho
  have hp0 : p d = 0 := Nat.eq_zero_of_not_pos fun hp => hfr (.inr hp)
  have hc0 : c d = 0 := by have := h.notCall d; have := hx.mine; have := hx.held; omega
  -- an undercounting entry about `d` after the step was there before it
  have hback : ∀ x ∈ s'.g.L, x.target = d → x.src = none → x.weight < 0 → x ∈ s.g.L := by
    intro x hxm hxa hs hw
    rcases h.pend_eq with hp | hps | hst
    · exact h.step.negSrcless_back hd.deletions hp ho hrc ho' x hxm hxa hs hw
    · have hpl := hps.ledger
      have hnew : s.g.L.count x < s'.g.L.count x → x ∈ s.g.L := fun hlt => by
        cases x with
        | incPending a =>
          simp only [InFlight.target] at hxa; subst hxa
          have := h.step.incPending_le hd.deletions a
          omega
        | edgeInc r a =>
          simp only [InFlight.target] at hxa; subst hxa
          obtain ⟨y, hy⟩ := hps.edgeInc_new hlt
          exact absurd hy (hx.not_ownsEdge hd.inv y)
        | skippedInc a =>
          simp only [InFlight.target] at hxa; subst hxa
          have h1 : Layout.rcSticky < 1 := by decide
          have h2 : Layout.rcStickyDrop < 1 := by decide
          rcases hpl.2.2 a o hlt ho' with h3 | h3 <;> rw [hrc] at h3 <;> omega
        | stale y a => simp [InFlight.src] at hs
        | decPending a => simp [InFlight.weight] at hw
        | skippedDrop a => simp [InFlight.weight] at hw
        | ghost a => simp [InFlight.weight] at hw
        | reset a dd =>
          have := hpl.1.count_eq (x := .reset a dd) ⟨nofun, nofun, nofun⟩
          omega
      by_cases hlt : s.g.L.count x < s'.g.L.count x
      · exact hnew hlt
      · exact List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hxm; omega)
    · exact hst.negSrcless_back ho hrc ho' x hxm hxa hs hw
  refine ⟨⟨o, ho', hrc⟩, by rw [h.mine_eq]; exact hx.mine, ?_, ?_, ?_⟩
  · rw [h.step.held d, hp0, hc0, hx.held]
  · intro x hxm hxa
    cases hs : x.src with
    | some _ => exact .inl rfl
    | none =>
      refine .inr (Int.not_lt.mp fun hw => ?_)
      rcases hx.noNeg x (hback x hxm hxa hs hw) hxa with h' | h'
      · rw [hs] at h'; cases h'
      · omega
  · intro hr
    exact (Classical.em (s.g.Reserved d)).elim hx.notRes fun hn => h.newReserved d hr hn hx.visible

end CallExcl

/-! ## The layout across other threads' steps, an exclusive exempt array -/

section LaidE

variable {Ψ : RetPolicy} {Q P : Nat → Prop} {hf : Nat → Nat}

/-- An empty array has no slot. -/
theorem array_nil_refs_count (cap y : Nat) : (ObjBody.array cap []).refs.count y = 0 := by
  simp [ObjBody.refs, ObjBody.fields]

/-- **What the call sees but through exempt empty arrays**: with the
call's own references to the arrays `E` left out of the roots, the call
sees all it saw but the arrays themselves, an empty array having no slot. -/
theorem Visible.sees_drop {s : RunState} {E : List Nat}
    (hb : ∀ d ∈ E, ∃ h₀ cap, s.g.V.heap d = some (h₀, .array cap [])) {b : Nat} (hv : Visible hf s b) :
    b ∈ E ∨ s.g.Sees (fun r => if r ∈ E then 0 else s.mine r + hf r) b := by
  induction hv with
  | @root r hr =>
    by_cases e : r ∈ E
    · exact .inl e
    · rcases hr with hr | hr
      · exact .inr (.root (.inl (by simp only [e, ↓reduceIte]; exact hr)))
      · exact .inr (.root (.inr hr))
  | @edge y z oy _ hoy hlt hP ih =>
    rcases ih with hyE | ih
    · obtain ⟨h₀, cap, hy⟩ := hb y hyE
      rw [hy] at hoy; cases hoy
      rw [array_nil_refs_count] at hlt; omega
    · exact .inr (.edge ih hoy hlt hP)

/-- The roots left out only shrink what the call sees. -/
theorem GState.Sees.drop_visible {s : RunState} {E : List Nat} {b : Nat}
    (hs : s.g.Sees (fun r => if r ∈ E then 0 else s.mine r + hf r) b) : Visible hf s b :=
  hs.trans_roots fun r hr => .root (by
    rcases hr with hr | hr
    · refine .inl ?_
      by_cases e : r ∈ E
      · simp [e] at hr
      · simp only [e, ↓reduceIte] at hr; exact hr
    · exact .inr hr)

/-- The exempt arrays' clause of `RunState.LaidE` after a step changing
none of them. -/
theorem RunState.LaidE.exempt_of {s s' : RunState} {E : List Nat} (hV : s.LaidE A hf E)
    (hfr : ∀ x ∈ E, ¬ s.g.Changed s'.g x) :
    ∀ x ∈ E, ∃ h cap rd₀, s'.g.V.heap x = some (h, .array cap []) ∧
      WritesOnly rd₀ s'.g.rd (x + Layout.offSize) 8 ∧ ObjAt A rd₀ x (h, .array cap []) ∧
      ZeroPadded rd₀ x (h, .array cap []) := fun x hxE => by
  have hheap : s'.g.V.heap x = s.g.V.heap x :=
    Classical.byContradiction fun hne => hfr x hxE (.inl hne)
  obtain ⟨h₀, cap, rd₀, hbd, hw₀, hobj₀, hzp₀⟩ := hV.2 x hxE
  have hag : Agree s.g.rd s'.g.rd x (Obj.extent (h₀, ObjBody.array cap [])) :=
    Classical.byContradiction fun hn => hfr x hxE (.inr ⟨_, hbd, hn⟩)
  obtain ⟨rd₁, h1, h2, h3⟩ := exemptArray_transport hag ⟨rd₀, hw₀, hobj₀, hzp₀⟩
  exact ⟨h₀, cap, rd₁, by rw [hheap]; exact hbd, h1, h2, h3⟩

/-- **Another thread's step keeps the layout but for exclusively held
empty arrays**, as `OtherStepP.laid`: what the call sees after the step but
the arrays was present and visible before it, or marked by it, or is
fresh. An assumed step keeps the layout off what the call's and the
caller's references, the arrays' own left out, do not see (its premise at
`R = mine + hf` but `E`): an array, owned by no edge (`CallExcl.unowned`),
is not seen by them, and its own reference sees only it (it has no slot).
The arrays' heap entries and bytes are left as they are
(`OtherStepP.excl_frame`). At `E = []` this is `OtherStepP.laid` at
`DisciplineS`. -/
theorem OtherStepP.laidE {W : List Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepP A Ψ Q P hf c p s s') (hd : DisciplineS Q P hf W s)
    (hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w))
    {E : List Nat} (hx : ∀ d ∈ E, CallExcl s d) (hV : s.LaidE A hf E) : s'.LaidE A hf E := by
  have hfr : ∀ d ∈ E, ¬ (s.g.Changed s'.g d ∨ 0 < p d) := fun d hd' => h.excl_frame hd hkeep (hx d hd')
  have hheap : ∀ d ∈ E, s'.g.V.heap d = s.g.V.heap d := fun d hd' =>
    Classical.byContradiction fun hne => hfr d hd' (.inl (.inl hne))
  refine ⟨?_, hV.exempt_of fun x hxE hc => hfr x hxE (.inl hc)⟩
  obtain ⟨M, -, hvb, hMo, -, -, -⟩ := h.visible_backB hd.toB
  have hm : s'.mine = s.mine := h.mine_eq
  have hM : s.g.V.LaidOff A (· ∉ M) s.g.rd :=
    ⟨⟨fun a o ho haM => hMo a (Classical.byContradiction haM) o ho, hV.1.1.2⟩, hV.1.2⟩
  have hX₀ : ∀ a, (s'.g.V.heap a).isSome → a ∉ s'.g.D → a ∉ E →
      ((a ∈ s.g.D ∨ ¬ Visible hf s a ∨ a ∈ E) ∧ (s.g.V.heap a).isSome) ∧ a ∉ M →
        ¬ Visible hf s' a :=
    fun a ha' haD' had hX hv => by
      rcases hvb a hv with ⟨-, hv0 | haM⟩ | ⟨h0, -⟩
      · rcases hX.1.1 with haD | hnv | hE
        · have := h.1.D_back haD haD'; rw [this] at ha'; cases ha'
        · exact hnv hv0
        · exact had hE
      · exact hX.2 haM
      · simp [h0] at hX
  rcases h.1.laidOff hd.inv with hl | hl | hl
  · refine (hl _ (hV.1.present.inter hM)).mono_on fun a ha' hX => ?_
    by_cases haD' : a ∈ s'.g.D
    · exact .inl haD'
    by_cases had : a ∈ E
    · exact .inr (.inr had)
    rcases hX with hX | hX
    · exact .inr (.inl (hX₀ a ha' haD' had hX))
    · exact absurd hX haD'
  · -- an assumed step, at the call's and caller's references but the arrays'
    have hR : ∀ q, (fun r => if r ∈ E then 0 else s.mine r + hf r) q + c q ≤ s.g.held q :=
      fun q => by
        have := h.notCall q
        by_cases e : q ∈ E
        · simp only [e, ↓reduceIte]; omega
        · simp only [e, ↓reduceIte]; omega
    have hnd : ∀ d ∈ E, ¬ s.g.Sees (fun r => if r ∈ E then 0 else s.mine r + hf r) d := by
      intro d hdE
      refine OwnedReach.not_of_unowned ?_ ((hx d hdE).unowned hd.inv)
      rintro (h0 | ⟨⟨o, ho, hu, -⟩, -⟩)
      · simp [hdE] at h0
      · obtain ⟨o₁, ho₁, hrc⟩ := (hx d hdE).obj
        rw [ho₁] at ho; cases ho; rw [hrc] at hu; exact absurd hu (by decide)
    have hpre : s.g.V.LaidOff A (fun a => a ∈ s.g.D ∨
        ¬ s.g.Sees (fun r => if r ∈ E then 0 else s.mine r + hf r) a) s.g.rd :=
      hV.1.mono fun b hb => by
        rcases hb with hb | hb | hb
        · exact .inl hb
        · exact .inr fun hs => hb hs.drop_visible
        · exact .inr (hnd b hb)
    have hb' : ∀ d ∈ E, ∃ h₀ cap, s'.g.V.heap d = some (h₀, .array cap []) := fun d hdE => by
      obtain ⟨h₀, cap, -, hbd, -⟩ := hV.2 d hdE
      exact ⟨h₀, cap, by rw [hheap d hdE]; exact hbd⟩
    refine (hl _ hR hpre).mono fun b hb => ?_
    rcases hb with hb | hb
    · exact .inl hb
    · by_cases hbe : b ∈ E
      · exact .inr (.inr hbe)
      · refine .inr (.inl fun hv => hb ?_)
        rcases Visible.sees_drop hb' hv with e | hs
        · exact absurd e hbe
        · rw [hm] at hs; exact hs
  · -- a writer's step: its destination after it is hidden (`PendingEdgesWF.hidden`)
    have hd' := hd.otherStepB h hkeep
    refine (hl.laidOff (hV.1.present.inter hM)).mono_on fun a ha' hX => ?_
    by_cases haD' : a ∈ s'.g.D
    · exact .inl haD'
    by_cases had : a ∈ E
    · exact .inr (.inr had)
    rcases hX with hX | ⟨w, hw, rfl⟩
    · exact .inr (.inl (hX₀ _ ha' haD' had hX))
    · exact .inr (.inl (hd'.pendingEdge.hidden w hw))

/-- **Another thread's step keeps exclusively held exempt arrays, the
layout but for them, and the storage tokens**: its legacy image one or
two `OtherStepP` steps (`OtherStepT.legacy`, the call's writers kept:
`OtherStepT.callWriters`), or a partial checked landing of another
thread's writer, which changes only a shared count: the layout kept
whatever the exceptions (`EnvStale.laidOffAny`), what the call sees after
it seen before it (`WriterLand.visible_back`), its ledger a part of the
one before, its tokens and pending blocks kept. -/
theorem OtherStepT.laidE {W : List Nat} {t : Nat} {c p : Nat → Nat} {s s' : RunState}
    (h : OtherStepT A Ψ Q P t (· ∈ W) hf c p s s') (hd : DisciplineS Q P hf W s)
    {E : List Nat} (hx : ∀ d ∈ E, CallExcl s d) (hV : s.LaidE A hf E) (ht : s.g.TokensOK) :
    (∀ d ∈ E, CallExcl s' d) ∧ s'.LaidE A hf E ∧ s'.g.TokensOK := by
  have hkeep : ∀ w : EdgeWriter, w.dst ∈ W → s'.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
    fun w hw => h.callWriters w hw
  have hwf : ∀ w ∈ s.g.writers, w.dst ∉ s.g.D ∧ ¬ s.g.Reserved w.dst := fun w hw =>
    ⟨(hd.pendingEdge.wf w hw).notD, (hd.pendingEdge.wf w hw).notReserved⟩
  rcases h.legacy hwf with hP | ⟨s₂, hcw₂, hP₁, hP₂, t', b, he⟩ | ⟨t', w, b, k, -, hl⟩
  · exact ⟨fun d hdE => hP.excl_keep hd hkeep (hx d hdE),
      hP.laidE hd hkeep hx hV, EnvStepP.tokens hP.step hV.1 ht⟩
  · have hc : ∀ w : EdgeWriter, s'.g.pend.count (.writer w) = s₂.g.pend.count (.writer w) := fun w => by
      rw [he, List.count_erase]; simp
    have hk₁ : ∀ w : EdgeWriter, w.dst ∈ W → s₂.g.pend.count (.writer w) = s.g.pend.count (.writer w) :=
      fun w hw => by rw [← hc w]; exact hkeep w hw
    -- the get records count the same at the erased check's two sides
    have hg : ∀ y (op : PendingOp), op.getWord? y ≠ none →
        s'.g.pend.count op = s₂.g.pend.count op := fun y op hop => by
      rw [he, List.count_erase]
      have : (PendingOp.staleCheck t' b == op) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e; exact hop rfl
      simp [this]
    have hrec₁ : ∀ y, s.callWin = some y → ∀ op : PendingOp, op.getWord? y ≠ none →
        s₂.g.pend.count op = s.g.pend.count op := fun y hy op hop => by
      rw [← hg y op hop]; exact h.callWinRec y hy op hop
    have hd₂ := (hd.otherStepP hP₁ hk₁ (hcw₂.trans h.callWin) hrec₁).2.1
    have hx₂ : ∀ d ∈ E, CallExcl s₂ d := fun d hdE => hP₁.excl_keep hd hk₁ (hx d hdE)
    have hV₂ := hP₁.laidE hd hk₁ hx hV
    exact ⟨fun d hdE => hP₂.excl_keep hd₂ (fun w _ => hc w) (hx₂ d hdE),
      hP₂.laidE hd₂ (fun w _ => hc w) hx₂ hV₂,
      EnvStepP.tokens hP₂.step hV₂.1 (EnvStepP.tokens hP₁.step hV.1 ht)⟩
  · have hfr : ∀ d ∈ E, ¬ (s.g.Changed s'.g d ∨ 0 < p d) := fun d hdE => h.excl_frame hd (hx d hdE)
    obtain ⟨-, -, hheld, hD, hmk, -, -, -, -, -⟩ := hl.facts
    have hRes : ∀ x, s'.g.Reserved x ↔ s.g.Reserved x := fun x => by
      unfold GState.Reserved; rw [hmk]
    have hx' : ∀ d ∈ E, CallExcl s' d := fun d hdE => by
      have hxd := hx d hdE
      obtain ⟨o, ho, hrc⟩ := hxd.obj
      have hheap : s'.g.V.heap d = s.g.V.heap d :=
        Classical.byContradiction fun hne => hfr d hdE (.inl (.inl hne))
      exact ⟨⟨o, by rw [hheap]; exact ho, hrc⟩, by rw [h.mine_eq]; exact hxd.mine,
        by rw [hheld]; exact hxd.held, fun y hy hya => hxd.noNeg y (hl.mem_L hy) hya,
        fun hr => hxd.notRes ((hRes d).1 hr)⟩
    obtain ⟨hpre, s₁, hcl, htake⟩ := hl
    obtain ⟨s₃, hs, -, -, e⟩ := hcl.envStale
    refine ⟨hx', ⟨?_, hV.exempt_of fun x hxE hc => hfr x hxE (.inl hc)⟩, ?_⟩
    · have hl₁ : s'.g.V.LaidOff A (fun b => b ∈ s.g.D ∨ ¬ Visible hf s b ∨ b ∈ E) s'.g.rd := by
        rw [htake.1, htake.2.1, e]; exact hs.laidOffAny hV.1
      refine hl₁.mono fun a ha => ?_
      rcases ha with ha | ha | ha
      · exact .inl (by rw [hD]; exact ha)
      · exact .inr (.inl fun hv => ha (WriterLand.visible_back ⟨hpre, s₁, hcl, htake⟩ h.mine_eq hv))
      · exact .inr (.inr ha)
    · obtain ⟨hV', -, -, -, -, -, hraw, hresv, -⟩ := htake
      have hst : EnvStepP A [] (fun _ => False) (fun _ => True) (fun _ => 0) (fun _ => 0)
          (fun q => if q = b then k else 0) s.g s₃ := .stale hs
      exact GState.TokensOK.of_envStepP hst hV.1 ht (by rw [hraw, e]) (by rw [hresv, e])
        (by rw [hV', e])

end LaidE

end LeanObjectModel
