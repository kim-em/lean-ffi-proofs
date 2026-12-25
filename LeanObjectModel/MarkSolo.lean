/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.MarkPrivate
public import LeanObjectModel.CallLiftI
public import LeanObjectModel.BigTemp

/-!
# The call's own marking of a private result, run alone to its end

`OwnStep.markStart_of_private` (`MarkPrivate.lean`) starts the call's
own `lean_mark_mt` of a private result as one of its own steps. This
file runs that marking forward, with no other thread's step between its
iterations, to its finish: from a state of the discipline, laid out,
the call idle and it or its caller's frame holding a reference to an
object `r` whose `MarkSet`
`M` has no object of `Q` (the start asks besides `r` unshared, in
`lean_mark_mt`'s domain, and `M` private), the start's state
(`RunState.markStart`) reaches, by the call's own iterations alone
(`MarkSplit.step` as `OwnStepM.walk`), a state whose record's worklist
is empty, and one more own step (`MarkSplit.finish`) leaves the call
idle again, the `MarkSet` `M` of `r` written (`MarkWrites`), every
other part of the state that of the idle state before the start (the
finish erases the record the start appended) but the ledger, which gains
only reset corrections (`markResetLedger`). So the call's marking alone
is a mark segment (`MarkSegment.solo`), and `ThunkForceShared.MarkPhase`'s
marking disjunct holds with empty runs of the other threads
(`ThunkForceShared.MarkPhase.of_private`, `MarkPublish.lean`).

The iterations' premises come from the start's state: what the walk
pops and marks is reached from `r` through the call's owning edges
(`MarkReach.callAccessible`), so it is visible, off the deletion list,
with no `stale` slot (`CallAccessible.noStale`) and laid out, the counts
written so far keeping the layout (`AllocView.LaidOff.markWrites`). The
heap need not be closed (a `stale` slot may name a freed address), so
the walk's termination is `markRun_terminates_of`: only the marked
objects' references need be allocated. The finish's premises are the
`MarkSet`'s closure (an unshared child is marked) and the discipline at
the start (a shared child the call reaches is off the deletion list and
no marking's, `Discipline.markedHidden`; what the call's references reach
is no other marking's, `Discipline.reserved`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-! ## What the call reaches from its root -/

/-- What the call reaches is visible, allocated and off the deletion list,
in the discipline. -/
theorem CallAccessible.live_of {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {x : Nat}
    (hd : Discipline Q hf u) (h : CallAccessible hf u x) :
    (u.g.V.heap x).isSome ∧ x ∉ u.g.D :=
  h.visible.live hd.inv.1 fun q => by have := hd.markHeld_le q; omega

/-- What the call reaches has no `stale` slot, in the discipline
(`Discipline.staleSource`). -/
theorem CallAccessible.noStale {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {x : Nat}
    (hd : Discipline Q hf u) (h : CallAccessible hf u x) (z : Nat) :
    u.g.L.count (.stale x z) = 0 := by
  refine Nat.eq_zero_of_not_pos fun hpos => ?_
  rcases hd.staleSource x z hpos with hD | hv
  · exact (h.live_of hd).2 hD
  · exact hv h.visible

/-- The call reaches the references of what it reaches, in the
discipline: they are owning edges, no `stale` slot among them. -/
theorem CallAccessible.child {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {x b : Nat}
    {o : Obj} (hd : Discipline Q hf u) (h : CallAccessible hf u x) (ho : u.g.V.heap x = some o)
    (hb : b ∈ o.2.refs) : CallAccessible hf u b :=
  .edge h ho (by rw [h.noStale hd]; exact List.count_pos_iff.mpr hb) trivial

/-- What a marking from a root the call holds reaches, the call reaches,
in the discipline. -/
theorem MarkReach.callAccessible {Q : Nat → Prop} {hf : Nat → Nat} {u : RunState} {P : Int → Bool}
    {r c : Nat} (hd : Discipline Q hf u) (hm : 0 < u.mine r + hf r) (h : MarkReach P u.g.V.heap r c) :
    CallAccessible hf u c := by
  induction h with
  | root => exact .root (.inl (by omega))
  | child _ ha hb _ _ ih => exact ih.child hd ha hb

/-! ## The walk's termination on a heap not closed -/

section WalkEnd

variable {P : Int → Bool} {f : Int → Int} {H : LeanHeap} {w : Nat}

/-- **The traversal terminates when what it marks refers only to objects**:
on a heap with a finite support, from a root that is a tagged scalar or
an object, every object the traversal reaches (`MarkReach`) referring
only to allocated objects, some run reaches an empty worklist, its
growth requests met (as `markRun_terminates`: a run may instead fail at
one, which this does not exclude), given that a written count is no
longer one the traversal marks (`hPf`; otherwise a self-referencing
object would be pushed again forever). The heap itself need not be closed
(`markRun_terminates`). -/
theorem markRun_terminates_of {S : List Nat} (hPf : ∀ rc, P rc = true → P (f rc) = false)
    (hS : Support H S) (hw : IsScalar w ∨ H.Live w) (hw' : IsScalar w → H w = none)
    (hcl : ∀ c, MarkReach P H w c → ∀ o, H c = some o → ∀ b ∈ o.2.refs, H.Live b) :
    ∃ t, MarkRun P f (.start H w) t ∧ t.todo = [] := by
  have hbound : ∀ s, MarkInv P f H w s → s.done.length ≤ S.length := fun s hI =>
    List.Nodup.length_le_of_subset hI.nodup fun c hc => by
      obtain ⟨o, ho, -⟩ := (hI.sound c hc).live
      exact hS.2 c (by simp [ho])
  -- an iteration exists from every state with a word on its worklist
  have prog : ∀ s, MarkInv P f H w s → ∀ x rest, s.todo = x :: rest →
      ∃ t, MarkStep P f s t ∧ (t.done.length = s.done.length + 1 ∨
        (t.done = s.done ∧ t.todo.length < s.todo.length)) := by
    intro s hI x rest he
    by_cases hx : IsScalar x
    · exact ⟨_, .skip he (.inl hx), .inr ⟨rfl, by rw [he]; simp⟩⟩
    have hl : H.Live x := by
      rcases hI.todo x (he ▸ List.mem_cons_self) with rfl | ⟨c, hc, oc, hoc, hxc⟩
      · exact hw.resolve_left hx
      · exact hcl c (hI.sound c hc) oc hoc x (ObjBody.mem_refs_iff.mpr ⟨hxc, hx⟩)
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hI.heap ▸ LeanHeap.markRc_live.mpr hl :
      (s.heap x).isSome)
    cases hp : P o.1.rc
    · exact ⟨_, .skip he (.inr ⟨o, ho, hp⟩), .inr ⟨rfl, by rw [he]; simp⟩⟩
    · refine ⟨_, .mark he hx ho hp, .inl ?_⟩
      rw [(MarkWalk.foldl_push _ _).2.1]; simp
  have main : ∀ n m s, S.length - s.done.length = n → s.todo.length = m → MarkInv P f H w s →
      ∃ t, MarkRun P f s t ∧ t.todo = [] := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro s hn hm hI
        cases ht : s.todo with
        | nil => exact ⟨s, .refl s, ht⟩
        | cons x rest =>
          obtain ⟨t, hst, hd⟩ := prog s hI x rest ht
          have hIt := hI.step hPf hw' hst
          have hb := hbound t hIt
          rcases hd with hd | ⟨hd, hl⟩
          · obtain ⟨u, hu, he⟩ := ihn (S.length - t.done.length) (by omega) _ t rfl rfl hIt
            exact ⟨u, .step hst hu, he⟩
          · obtain ⟨u, hu, he⟩ := ihm t.todo.length (by omega) t (by rw [hd]; exact hn) rfl hIt
            exact ⟨u, .step hst hu, he⟩
  exact main _ _ _ rfl rfl MarkInv.start

end WalkEnd

/-! ## The record list of the call's run alone -/

theorem List.getElem?_append_length {α : Type} (l : List α) (a : α) :
    (l ++ [a])[l.length]? = some a := by simp

theorem List.set_append_length {α : Type} (l : List α) (a b : α) :
    (l ++ [a]).set l.length b = l ++ [b] := by simp

theorem List.eraseIdx_append_length {α : Type} (l : List α) (a : α) :
    (l ++ [a]).eraseIdx l.length = l := by
  rw [_root_.List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

/-- A ledger grown only by reset corrections has the `stale` entries it had. -/
theorem List.count_stale_append_resets {L K : List InFlight}
    (hK : ∀ e ∈ K, ∃ a d, e = .reset a d) (y z : Nat) :
    (L ++ K).count (.stale y z) = L.count (.stale y z) := by
  have h0 : K.count (.stale y z) = 0 := _root_.List.count_eq_zero_of_not_mem fun h => by
    obtain ⟨a, d, e⟩ := hK _ h; cases e
  rw [_root_.List.count_append, h0, Nat.add_zero]

/-- `markResetLedger`'s entries are reset corrections. -/
theorem markResetLedger_resets {H : LeanHeap} {S : List Nat} {held : Nat → Nat} {L : List InFlight}
    {M : List Nat} : ∀ e ∈ markResetLedger H S held L M, ∃ a d, e = .reset a d := fun _ he => by
  obtain ⟨c, -, -, -, rfl⟩ := markResetLedger_mem he
  exact ⟨c, _, rfl⟩

theorem markResetLedger_append {H : LeanHeap} {S : List Nat} {held : Nat → Nat} {L : List InFlight}
    (M N : List Nat) :
    markResetLedger H S held L (M ++ N) = markResetLedger H S held L M ++ markResetLedger H S held L N :=
  List.filterMap_append

/-- **The corrections of a walk's later marks are those at its start**:
after the counts of `D` are written and their corrections appended, the
corrections of objects `N` not in `D` are those the heap and ledger at
the start give (the edges do not change, the written counts are not
`N`'s, the appended entries are at `D`). -/
theorem markResetLedger_markRc_append {H : LeanHeap} {S : List Nat} {held : Nat → Nat}
    {L : List InFlight} {D N : List Nat} (hnd : D.Nodup) (hdis : ∀ c ∈ N, c ∉ D) :
    markResetLedger (H.markRc D markMtRc) S held (L ++ markResetLedger H S held L D) N =
      markResetLedger H S held L N := by
  have hled : ∀ c, c ∉ D → ledgerAt (L ++ markResetLedger H S held L D) c = ledgerAt L c :=
    fun c hc => by simp [ledgerAt_append, ledgerAt_markResetLedger hnd, hc]
  generalize L ++ markResetLedger H S held L D = L' at hled ⊢
  induction N with
  | nil => rfl
  | cons c N ih =>
    have hcD := hdis c List.mem_cons_self
    have hg : resetGap (H.markRc D markMtRc) S held L' c = resetGap H S held L c := by
      simp only [resetGap, edgesFrom_markRc, hled c hcD]
    have ih' := ih fun d hd => hdis d (List.mem_cons_of_mem _ hd)
    simp only [markResetLedger, List.filterMap_cons] at ih' ⊢
    rw [hg, LeanHeap.markRc_of_not_mem hcD, ih']

/-- An encoded object's count is a 32-bit one (`Obj.WF`). -/
theorem ObjAt.rcRange {rd : ByteReader} {a : Nat} {o : Obj} (h : ObjAt A rd a o) : RcRange o.1.rc := by
  have hwf := h.2.1
  obtain ⟨hdr, b⟩ := o
  unfold Obj.WF at hwf
  exact ⟨hwf.1, hwf.2.1⟩

/-- In a laid-out heap, objects' count words are apart. -/
theorem LeanHeap.LaidOff.countApart {X : Nat → Prop} {H : LeanHeap} {rd : ByteReader}
    (hl : H.LaidOff A X rd) :
    ∀ a b oa ob, H a = some oa → H b = some ob → a ≠ b → a + 4 ≤ b ∨ b + 4 ≤ a :=
  fun a b oa ob ha hb hab => by
    have h8a := (hl.ok ha).2
    have h8b := (hl.ok hb).2
    rcases hl.2.2 a b oa ob ha hb hab with h | h <;> omega

/-! ## One iteration of the call's marking, alone -/

/-- **One iteration of the call's own marking, run alone, is one of its
own steps.** From `u₀`, a state of the discipline, laid out, the call
idle and it or its caller's frame holding a reference to `r`, whose
`MarkSet` `M` has no object of `Q`: a state that is `u₀` but for the
call's record appended, for its view and bytes, those the record tracks
(`Marking.Tracks`: `u₀`'s with the counts the walk from `r` has marked so
far written), and for the ledger, grown only by reset corrections,
takes the walk's next iteration as an `OwnStepM.walk` of
`MarkSplit.step`, to a state of the same form, its record the
iteration's (`Marking.iter`). -/
theorem OwnStepM.markSolo_iter {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : 0 < u₀.mine r + hf r) (hw : IsScalar r → u₀.g.V.heap r = none)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q₀ x)
    {rec : Marking} {V : AllocView} {rd : ByteReader} {L : List InFlight}
    (hroot : rec.root = r) (hres : rec.res = M) (hfl : rec.failed = false)
    (hpk : rec.parked = fun q => u₀.mine q + hf q) (hby : rec.byCall = true)
    (htr : rec.Tracks u₀.g.V u₀.g.rd V rd)
    (hL : ∃ K, L = u₀.g.L ++ K ∧ ∀ e ∈ K, ∃ a d, e = .reset a d)
    {t : MarkWalk} (hst : MarkStep isUnshared markMtRc (rec.walk V.heap) t) :
    ∃ V' rd' L', OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0)
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
        { u₀ with
          g := { u₀.g with V := V', rd := rd', L := L', marks := u₀.g.marks ++ [rec.iter t] } } ∧
      (rec.iter t).Tracks u₀.g.V u₀.g.rd V' rd' ∧ (rec.iter t).walk V'.heap = t ∧
      ∃ K, L' = u₀.g.L ++ K ∧ ∀ e ∈ K, ∃ a d, e = .reset a d := by
  obtain ⟨K, rfl, hK⟩ := hL
  subst hroot
  have hst₀ := hst
  have hsep := hl.1.countApart
  obtain ⟨t₀, hr₀, hwk, hW₀⟩ := htr.walk hw
  rw [hwk] at hst
  have hI := MarkInv.start.run (fun _ h => isUnshared_markMtRc h) hw hr₀
  have hdn : rec.done = t₀.done := by rw [← hwk]; rfl
  have htd₀ : t₀.todo = rec.todo := by rw [← hwk]; rfl
  -- what the walk reaches, the call reaches: laid out, off the deletion list, no `stale` slot
  have hacc : ∀ c, MarkReach isUnshared u₀.g.V.heap rec.root c → CallAccessible hf u₀ c :=
    fun c h => MarkReach.callAccessible hd hm h
  have notX : ∀ c, CallAccessible hf u₀ c → ¬ (c ∈ u₀.g.D ∨ ¬ Visible hf u₀ c) :=
    fun c h hx => hx.elim (fun hD => (h.live_of hd).2 hD) fun hv => hv h.visible
  have hlV : V.LaidOff A (fun a => a ∈ u₀.g.D ∨ ¬ Visible hf u₀ a) rd :=
    AllocView.LaidOff.markWrites hl
      (fun c hc => by obtain ⟨o, ho, -⟩ := (hI.sound c hc).live; simp [LeanHeap.Live, ho])
      (fun c _ o ho hX => markMtRc_range (hl.1.objAt ho hX).rcRange) hW₀
  have hVh : V.heap = u₀.g.V.heap.markRc t₀.done markMtRc := by rw [hW₀.1]
  obtain ⟨x, rest, htd⟩ : ∃ x rest, rec.todo = x :: rest := by
    have := hst.todo_ne
    rw [htd₀] at this
    cases e : rec.todo with
    | nil => exact absurd e this
    | cons x rest => exact ⟨x, rest, rfl⟩
  -- the popped word, when not a tagged scalar, is reached by the call
  have hxacc : ¬ IsScalar x → CallAccessible hf u₀ x := fun hx => by
    rcases hI.todo x (by rw [htd₀, htd]; exact List.mem_cons_self) with h | ⟨c, hc, oc, hoc, hxc⟩
    · rw [h]; exact .root (.inl (by omega))
    · exact (hacc c (hI.sound c hc)).child hd hoc (ObjBody.mem_refs_iff.mpr ⟨hxc, hx⟩)
  have hxD : ¬ IsScalar x → x ∉ u₀.g.D ∧ CountWordAt A V rd x := fun hx => by
    have ha := hxacc hx
    obtain ⟨hsome, hD⟩ := ha.live_of hd
    have hs : (V.heap x).isSome := by
      rw [hVh]; exact LeanHeap.markRc_live.mpr hsome
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨hD, hlV.countWordAt ho (notX x ha)⟩
  -- what the iteration marks: nothing, or the popped object
  have hr₁ := hr₀.snoc hst
  obtain ⟨-, -, hsound₁⟩ := MarkRun.heap_eq (fun _ h => isUnshared_markMtRc h) hw hr₁
  have hN : t.done.drop rec.done.length = [] ∨ ∃ y, t.done.drop rec.done.length = [y] := by
    rw [hdn]
    rcases hst.marked with h | ⟨y, -, -, -, -, -, -, h⟩
    · exact .inl h
    · exact .inr ⟨y, h⟩
  have hpw : (t.done.drop rec.done.length).Pairwise fun c d => c + 4 ≤ d ∨ d + 4 ≤ c := by
    rcases hN with h | ⟨y, h⟩ <;> rw [h]
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  obtain ⟨rd', hW⟩ := markWrites_exists V rd markMtRc hpw
  have hy : ∀ y ∈ t.done.drop rec.done.length, y ∈ rec.res ∧ ¬ Q₀ y ∧ ∀ o, V.heap y = some o →
      ObjAt A rd y o ∧ ∀ z, (u₀.g.L ++ K).count (.stale y z) = 0 := by
    intro y hy
    have hreach := hsound₁ y (List.mem_of_mem_drop hy)
    have hyM := hM.complete hreach
    refine ⟨hres ▸ hyM, hQ y hyM, fun o ho => ⟨hlV.1.objAt ho (notX y (hacc y hreach)), fun z => ?_⟩⟩
    rw [List.count_stale_append_resets hK]
    exact (hacc y hreach).noStale hd z
  obtain ⟨S, hS, -⟩ := hd.inv.1
  have hSV : Support V.heap S := by rw [hVh]; exact hS.markRc
  obtain ⟨hr', hW₂, htr'⟩ := htr.iter hw hsep hst₀ hW
  refine ⟨{ V with heap := V.heap.markRc (t.done.drop rec.done.length) markMtRc }, rd',
    u₀.g.L ++ K ++ markResetLedger V.heap S u₀.g.held (u₀.g.L ++ K) (t.done.drop rec.done.length),
    ?_, htr', ?_, ?_⟩
  · refine .walk (.step (i := u₀.g.marks.length) (List.getElem?_append_length _ _) hfl htd hst₀ hxD
      hy hSV hW rfl rfl rfl rfl rfl rfl (List.set_append_length _ _ _).symm rfl) ?_ ?_ ?_
      rfl rfl rfl rfl rfl
    · simp [List.filter_append, Marking.iter, hby]
    · intro r' hr' hb'
      simp only [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with (h | h) | (h | h)
      · rw [hidle r' h] at hb'; cases hb'
      · subst h; exact ⟨hfl, fun q => by rw [hpk]; exact Nat.le_refl _⟩
      · rw [hidle r' h] at hb'; cases hb'
      · subst h; exact ⟨hfl, fun q => by simp only [Marking.iter, hpk]; exact Nat.le_refl _⟩
    · rw [List.filter_append, GState.callIdle_iff.mp hidle]; simp [Marking.iter, hby]
  · have hh : u₀.g.V.heap.markRc t.done markMtRc = t.heap :=
      (MarkRun.heap_eq (fun _ h => isUnshared_markMtRc h) hw hr').1.symm
    have hV' := congrArg AllocView.heap hW₂.1
    simp only at hV'
    show (⟨_, t.todo, t.cap, t.reqs, t.done⟩ : MarkWalk) = t
    rw [hV', hh]
  · refine ⟨K ++ markResetLedger V.heap S u₀.g.held (u₀.g.L ++ K) (t.done.drop rec.done.length),
      by rw [List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hK e he
    · obtain ⟨c, -, -, -, rfl⟩ := markResetLedger_mem he
      exact ⟨c, _, rfl⟩

/-- **`OwnStepM.markSolo_iter` with the ledger pinned**: one iteration of
the call's own marking, run alone, is one of its own steps. From `u₀`, a
state of the discipline, laid out, the call idle and it or its caller's
frame holding a reference to `r`, whose `MarkSet` `M` has no object of
`Q₀` (an object of `Q \ Q₀` it may mark): a state that is `u₀` but for the
call's record appended, for its view and bytes, those the record tracks
(`Marking.Tracks`: `u₀`'s with the counts the walk from `r` has marked so
far written), and for the ledger, `u₀`'s with the corrections
`markResetLedger` gives at `u₀` for the record's marks so far,
takes the walk's next iteration as an `OwnStepM.walk` of
`MarkSplit.step`, to a state of the same form, its record the
iteration's (`Marking.iter`), its ledger those of the record's marks
after the iteration (`markResetLedger_markRc_append`: a later mark's
correction is the one at `u₀`). -/
theorem OwnStepM.markSolo_iterK {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : 0 < u₀.mine r + hf r) (hw : IsScalar r → u₀.g.V.heap r = none)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q₀ x)
    {rec : Marking} {V : AllocView} {rd : ByteReader} {L : List InFlight}
    (hroot : rec.root = r) (hres : rec.res = M) (hfl : rec.failed = false)
    (hpk : rec.parked = fun q => u₀.mine q + hf q) (hby : rec.byCall = true)
    (htr : rec.Tracks u₀.g.V u₀.g.rd V rd)
    (hL : ∃ S, Support u₀.g.V.heap S ∧
      L = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L rec.done)
    {t : MarkWalk} (hst : MarkStep isUnshared markMtRc (rec.walk V.heap) t) :
    ∃ V' rd' L', OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0)
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
        { u₀ with
          g := { u₀.g with V := V', rd := rd', L := L', marks := u₀.g.marks ++ [rec.iter t] } } ∧
      (rec.iter t).Tracks u₀.g.V u₀.g.rd V' rd' ∧ (rec.iter t).walk V'.heap = t ∧
      ∃ S, Support u₀.g.V.heap S ∧
        L' = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L (rec.iter t).done := by
  obtain ⟨S, hS, rfl⟩ := hL
  generalize hKd : markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L rec.done = K
  have hK : ∀ e ∈ K, ∃ a d, e = .reset a d := hKd ▸ markResetLedger_resets
  subst hroot
  have hst₀ := hst
  have hsep := hl.1.countApart
  obtain ⟨t₀, hr₀, hwk, hW₀⟩ := htr.walk hw
  rw [hwk] at hst
  have hI := MarkInv.start.run (fun _ h => isUnshared_markMtRc h) hw hr₀
  have hdn : rec.done = t₀.done := by rw [← hwk]; rfl
  have htd₀ : t₀.todo = rec.todo := by rw [← hwk]; rfl
  -- what the walk reaches, the call reaches: laid out, off the deletion list, no `stale` slot
  have hacc : ∀ c, MarkReach isUnshared u₀.g.V.heap rec.root c → CallAccessible hf u₀ c :=
    fun c h => MarkReach.callAccessible hd hm h
  have notX : ∀ c, CallAccessible hf u₀ c → ¬ (c ∈ u₀.g.D ∨ ¬ Visible hf u₀ c) :=
    fun c h hx => hx.elim (fun hD => (h.live_of hd).2 hD) fun hv => hv h.visible
  have hlV : V.LaidOff A (fun a => a ∈ u₀.g.D ∨ ¬ Visible hf u₀ a) rd :=
    AllocView.LaidOff.markWrites hl
      (fun c hc => by obtain ⟨o, ho, -⟩ := (hI.sound c hc).live; simp [LeanHeap.Live, ho])
      (fun c _ o ho hX => markMtRc_range (hl.1.objAt ho hX).rcRange) hW₀
  have hVh : V.heap = u₀.g.V.heap.markRc t₀.done markMtRc := by rw [hW₀.1]
  obtain ⟨x, rest, htd⟩ : ∃ x rest, rec.todo = x :: rest := by
    have := hst.todo_ne
    rw [htd₀] at this
    cases e : rec.todo with
    | nil => exact absurd e this
    | cons x rest => exact ⟨x, rest, rfl⟩
  -- the popped word, when not a tagged scalar, is reached by the call
  have hxacc : ¬ IsScalar x → CallAccessible hf u₀ x := fun hx => by
    rcases hI.todo x (by rw [htd₀, htd]; exact List.mem_cons_self) with h | ⟨c, hc, oc, hoc, hxc⟩
    · rw [h]; exact .root (.inl (by omega))
    · exact (hacc c (hI.sound c hc)).child hd hoc (ObjBody.mem_refs_iff.mpr ⟨hxc, hx⟩)
  have hxD : ¬ IsScalar x → x ∉ u₀.g.D ∧ CountWordAt A V rd x := fun hx => by
    have ha := hxacc hx
    obtain ⟨hsome, hD⟩ := ha.live_of hd
    have hs : (V.heap x).isSome := by
      rw [hVh]; exact LeanHeap.markRc_live.mpr hsome
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨hD, hlV.countWordAt ho (notX x ha)⟩
  -- what the iteration marks: nothing, or the popped object
  have hr₁ := hr₀.snoc hst
  obtain ⟨-, -, hsound₁⟩ := MarkRun.heap_eq (fun _ h => isUnshared_markMtRc h) hw hr₁
  have hN : t.done.drop rec.done.length = [] ∨ ∃ y, t.done.drop rec.done.length = [y] := by
    rw [hdn]
    rcases hst.marked with h | ⟨y, -, -, -, -, -, -, h⟩
    · exact .inl h
    · exact .inr ⟨y, h⟩
  have hpw : (t.done.drop rec.done.length).Pairwise fun c d => c + 4 ≤ d ∨ d + 4 ≤ c := by
    rcases hN with h | ⟨y, h⟩ <;> rw [h]
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  obtain ⟨rd', hW⟩ := markWrites_exists V rd markMtRc hpw
  have hy : ∀ y ∈ t.done.drop rec.done.length, y ∈ rec.res ∧ ¬ Q₀ y ∧ ∀ o, V.heap y = some o →
      ObjAt A rd y o ∧ ∀ z, (u₀.g.L ++ K).count (.stale y z) = 0 := by
    intro y hy
    have hreach := hsound₁ y (List.mem_of_mem_drop hy)
    have hyM := hM.complete hreach
    refine ⟨hres ▸ hyM, hQ y hyM, fun o ho => ⟨hlV.1.objAt ho (notX y (hacc y hreach)), fun z => ?_⟩⟩
    rw [List.count_stale_append_resets hK]
    exact (hacc y hreach).noStale hd z
  have hSV : Support V.heap S := by rw [hVh]; exact hS.markRc
  obtain ⟨hr', hW₂, htr'⟩ := htr.iter hw hsep hst₀ hW
  refine ⟨{ V with heap := V.heap.markRc (t.done.drop rec.done.length) markMtRc }, rd',
    u₀.g.L ++ K ++ markResetLedger V.heap S u₀.g.held (u₀.g.L ++ K) (t.done.drop rec.done.length),
    ?_, htr', ?_, ?_⟩
  · refine .walk (.step (i := u₀.g.marks.length) (List.getElem?_append_length _ _) hfl htd hst₀ hxD
      hy hSV hW rfl rfl rfl rfl rfl rfl (List.set_append_length _ _ _).symm rfl) ?_ ?_ ?_
      rfl rfl rfl rfl rfl
    · simp [List.filter_append, Marking.iter, hby]
    · intro r' hr' hb'
      simp only [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with (h | h) | (h | h)
      · rw [hidle r' h] at hb'; cases hb'
      · subst h; exact ⟨hfl, fun q => by rw [hpk]; exact Nat.le_refl _⟩
      · rw [hidle r' h] at hb'; cases hb'
      · subst h; exact ⟨hfl, fun q => by simp only [Marking.iter, hpk]; exact Nat.le_refl _⟩
    · rw [List.filter_append, GState.callIdle_iff.mp hidle]; simp [Marking.iter, hby]
  · have hh : u₀.g.V.heap.markRc t.done markMtRc = t.heap :=
      (MarkRun.heap_eq (fun _ h => isUnshared_markMtRc h) hw hr').1.symm
    have hV' := congrArg AllocView.heap hW₂.1
    simp only at hV'
    show (⟨_, t.todo, t.cap, t.reqs, t.done⟩ : MarkWalk) = t
    rw [hV', hh]
  · -- the ledger: the corrections of the walk's marks so far, at the start
    refine ⟨S, hS, ?_⟩
    have hnd : t.done.Nodup := (MarkInv.start.run (fun _ h => isUnshared_markMtRc h) hw hr₁).nodup
    have hpre : t₀.done ++ t.done.drop t₀.done.length = t.done := by
      exact List.prefix_iff_eq_append.mp hst.done_prefix
    have hdis : ∀ c ∈ t.done.drop t₀.done.length, c ∉ t₀.done := fun c hc hc₀ => by
      rw [← hpre] at hnd
      exact (List.nodup_append.mp hnd).2.2 c hc₀ c hc rfl
    have hnd₀ : t₀.done.Nodup := by rw [← hpre] at hnd; exact (List.nodup_append.mp hnd).1
    show _ = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L t.done
    rw [← hKd, hVh, hdn, markResetLedger_markRc_append hnd₀ hdis, List.append_assoc,
      ← markResetLedger_append, hpre]

/-- Writes of the counts of the same objects, listed in another order,
are the same writes. -/
theorem MarkWrites.congr {M M' : List Nat} {f : Int → Int} {V V' : AllocView}
    {rd rd' : ByteReader} (hmem : ∀ c, c ∈ M ↔ c ∈ M') (h : MarkWrites M f V rd V' rd') :
    MarkWrites M' f V rd V' rd' :=
  ⟨by rw [h.1, LeanHeap.markRc_congr hmem], fun x hx => h.2.1 x fun c hc => hx c ((hmem c).mp hc),
    fun c hc => h.2.2 c ((hmem c).mpr hc)⟩

/-! ## The finish of the call's marking, alone -/

/-- **The finish of the call's own marking, run alone, is one of its own
steps.** From `u₀` as in `OwnStep.markSolo_iter`, a state that is `u₀`
but for the call's record appended, tracking the sequential walk with an
empty worklist, for its view and bytes, those the record tracks (the
walk's count writes, already made by the iterations), and for the
ledger, grown only by reset corrections, takes `MarkSplit.finish` as an
`OwnStepM.walk` to the state with the record erased, `u₀`'s records
again; the finish writes nothing, and the view and bytes it keeps are
`u₀`'s with the counts of `M`, the `MarkSet` of `r`, written
(`MarkWrites`). -/
theorem OwnStepM.markSolo_finish {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : 0 < u₀.mine r + hf r) (hw : IsScalar r → u₀.g.V.heap r = none)
    (hM : MarkSet isUnshared u₀.g.V.heap r M)
    {rec : Marking} {V : AllocView} {rd : ByteReader} {L : List InFlight}
    (hroot : rec.root = r) (hres : rec.res = M) (hfl : rec.failed = false)
    (hpk : rec.parked = fun q => u₀.mine q + hf q) (hby : rec.byCall = true)
    (htr : rec.Tracks u₀.g.V u₀.g.rd V rd)
    (hL : ∃ K, L = u₀.g.L ++ K ∧ ∀ e ∈ K, ∃ a d, e = .reset a d) (he : rec.todo = []) :
    OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0)
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L } } ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd := by
  obtain ⟨K, rfl, hK⟩ := hL
  subst hroot
  obtain ⟨t₀, hr₀, htd₀, -, -, hdn, hW₀⟩ := htr
  have hset : MarkSet isUnshared u₀.g.V.heap rec.root t₀.done :=
    (MarkRun.complete (fun _ h => isUnshared_markMtRc h) hw hr₀ (by rw [← htd₀]; exact he)).1
  have hmem : ∀ c, c ∈ t₀.done ↔ c ∈ M := hset.mem_iff hM
  have hacc : ∀ c, MarkReach isUnshared u₀.g.V.heap rec.root c → CallAccessible hf u₀ c :=
    fun c h => MarkReach.callAccessible hd hm h
  have notX : ∀ c, CallAccessible hf u₀ c → ¬ (c ∈ u₀.g.D ∨ ¬ Visible hf u₀ c) :=
    fun c h hx => hx.elim (fun hD => (h.live_of hd).2 hD) fun hv => hv h.visible
  have hlV : V.LaidOff A (fun a => a ∈ u₀.g.D ∨ ¬ Visible hf u₀ a) rd :=
    AllocView.LaidOff.markWrites hl
      (fun c hc => by obtain ⟨o, ho, -⟩ := hset.live hc; simp [LeanHeap.Live, ho])
      (fun c _ o ho hX => markMtRc_range (hl.1.objAt ho hX).rcRange) hW₀
  have hVh : V.heap = u₀.g.V.heap.markRc t₀.done markMtRc := by rw [hW₀.1]
  refine ⟨.walk (.finish (i := u₀.g.marks.length) (List.getElem?_append_length _ _) hfl he
      (fun m hmd => ?_) rfl rfl rfl rfl rfl rfl rfl rfl (List.eraseIdx_append_length _ _).symm
      (fun x hx hreach => ?_) (fun x hx => ?_) rfl) ?_ ?_ ?_ rfl rfl rfl rfl rfl,
    hW₀.congr hmem⟩
  · -- a marked object is published: encoded, no `stale` slot, its children marked or shared
    rw [hdn] at hmd
    obtain ⟨o₀, ho₀, -⟩ := hset.live hmd
    have hma := hacc m (hset.sound m hmd)
    have hVm : V.heap m = some ({ o₀.1 with rc := markMtRc o₀.1.rc }, o₀.2) := by
      rw [hVh]; exact LeanHeap.markRc_of_mem hmd ho₀
    refine ⟨_, hVm, hlV.1.objAt hVm (notX m hma), fun z => ?_, fun b hb => ?_⟩
    · rw [List.count_stale_append_resets hK]; exact hma.noStale hd z
    have hba := hma.child hd ho₀ hb
    obtain ⟨hbs, hbD⟩ := hba.live_of hd
    obtain ⟨ob, hob⟩ := Option.isSome_iff_exists.mp hbs
    cases hub : isUnshared ob.1.rc
    · right
      have hbnd : b ∉ t₀.done := fun h => by
        obtain ⟨ob', hob', hu'⟩ := hset.live h
        rw [hob] at hob'; cases hob'; rw [hub] at hu'; cases hu'
      refine ⟨⟨ob, by rw [hVh, LeanHeap.markRc_of_not_mem hbnd]; exact hob, hub⟩, hbD, ?_⟩
      rintro ⟨r', hr', hbr⟩
      rcases List.mem_append.mp hr' with h | h
      · exact (hd.markedHidden b ⟨r', h, hbr⟩).1 (hidle.not_callReserved b) hba
      · rw [List.mem_singleton.mp h, hdn] at hbr; exact hbnd hbr
    · left; rw [hdn]; exact hset.closed m hmd o₀ ho₀ b hb ob hob hub
  · -- what the parked references reach is no other marking's
    have hca : CallAccessible hf u₀ x := by
      have h1 := hreach.of_refs (H' := u₀.g.V.heap) fun y o hy => by
        rw [hVh] at hy
        obtain ⟨o', ho', hb, -⟩ := LeanHeap.markRc_some hy
        exact ⟨o', ho', by rw [hb]⟩
      exact h1.congr_stale (fun y z => List.count_stale_append_resets hK y z)
        fun q hq => .inl (by rw [hpk] at hq; exact hq)
    rcases hx with hR | hMk
    · exact (hd.reserved x hR).1 (hidle.not_callReserved x) hca.visible
    · exact (hd.markedHidden x hMk).1 (hidle.not_callReserved x) hca
  · rw [hdn]; exact (hmem x).mpr (hres ▸ hx)
  · simp [List.filter_append, hby]
  · intro r' hr' hb'
    simp only [List.mem_append, List.mem_singleton] at hr'
    rcases hr' with (h | h) | h
    · rw [hidle r' h] at hb'; cases hb'
    · subst h; exact ⟨hfl, fun q => by rw [hpk]; exact Nat.le_refl _⟩
    · rw [hidle r' h] at hb'; cases hb'
  · show (u₀.g.marks.filter (·.byCall)).length ≤ 1
    rw [GState.callIdle_iff.mp hidle]; exact Nat.zero_le _

/-! ## The call's marking, alone, from its start to its finish -/

/-- **`GRun.markSoloRun` with the ledger pinned** (forward): from
`u₀`, a state of the discipline, laid out, the call idle and the call
or its caller's frame holding a reference to the object `r`
(`0 < u₀.mine r + hf r`, what the start parks; `OwnStepM.walk` admits a
root borrowed from the caller), whose `MarkSet` `M` (of `isUnshared`) has
no object of `Q₀` (an object of `Q \ Q₀` it may mark), the start's state
(`RunState.markStart`) reaches by the call's own iterations alone (`MarkSplit.step` as `OwnStepM.walk`,
the call marking throughout; the run's other threads' relation empty,
so no other thread's step) a state `s₁` from
which the finish (`MarkSplit.finish`, an `OwnStepM.walk`) leaves `u₀`
but for its view, bytes and ledger: `u₀`'s view and bytes with the
counts of `M` written (`MarkWrites`, so the heap is `u₀`'s with `M`'s
counts `markMtRc` of theirs), and `u₀`'s ledger with reset corrections
appended: `markResetLedger` at `u₀` for the walk's marks, in its order
(`tE.done`), over a support of `u₀`'s heap. So the call is idle again, its references,
the deletions, the markings and the operations in flight `u₀`'s. -/
theorem GRun.markSoloRunK {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat} {o : Obj}
    {M : List Nat} {tE : MarkWalk} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf)
    (hidle : u₀.g.CallIdle) (ho : u₀.g.V.heap r = some o) (hm : 0 < u₀.mine r + hf r)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q₀ x)
    (hrE : MarkRun isUnshared markMtRc (.start u₀.g.V.heap r) tE) (heE : tE.todo = []) :
    ∃ (c₄ p₄ : Nat → Nat) (s₁ : RunState) (V : AllocView) (rd : ByteReader) (K : List InFlight),
      GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (fun _ _ _ _ => False)
        c₄ p₄ (u₀.markStart hf r M) s₁ ∧
      OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0) s₁
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      (∀ rc ∈ s₁.g.marks, rc.byCall = true → rc.reqs = tE.reqs) ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧
      ∃ S, Support u₀.g.V.heap S ∧ K = markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L tE.done := by
  have hw : IsScalar r → u₀.g.V.heap r = none := fun hs => by
    have := (hl.1.ok ho).1.2.1
    simp only [IsScalar] at hs; omega
  -- the iterations, lifted one by one along the sequential walk
  have lift : ∀ a b, MarkRun isUnshared markMtRc a b → b.todo = [] →
      ∀ (rec : Marking) (V : AllocView) (rd : ByteReader) (L : List InFlight),
        rec.root = r → rec.res = M → rec.failed = false →
        rec.parked = (fun q => u₀.mine q + hf q) → rec.byCall = true →
        rec.Tracks u₀.g.V u₀.g.rd V rd →
        (∃ S, Support u₀.g.V.heap S ∧
          L = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L rec.done) →
        rec.walk V.heap = a →
        ∃ (c p : Nat → Nat) (rec' : Marking) (V' : AllocView) (rd' : ByteReader)
          (L' : List InFlight),
          GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (fun _ _ _ _ => False) c p
            { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
            { u₀ with
              g := { u₀.g with V := V', rd := rd', L := L', marks := u₀.g.marks ++ [rec'] } } ∧
          rec'.root = r ∧ rec'.res = M ∧ rec'.failed = false ∧
          rec'.parked = (fun q => u₀.mine q + hf q) ∧ rec'.byCall = true ∧
          rec'.Tracks u₀.g.V u₀.g.rd V' rd' ∧
          (∃ S, Support u₀.g.V.heap S ∧
            L' = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L rec'.done) ∧
          rec'.todo = [] ∧
          rec'.walk V'.heap = b := by
    intro a b h
    induction h with
    | refl =>
      intro hb rec V rd L h1 h2 h3 h4 h5 htr hL hwk
      exact ⟨_, _, rec, V, rd, L, .done _, h1, h2, h3, h4, h5, htr, hL,
        by rw [← hwk] at hb; exact hb, hwk⟩
    | @step s t _ hs _ ih =>
      intro hb rec V rd L h1 h2 h3 h4 h5 htr hL hwk
      subst hwk
      obtain ⟨V', rd', L', hown, htr', hwk', hL'⟩ :=
        OwnStepM.markSolo_iterK (Ψ := Ψ) hd hl hidle hm hw hM hQ h1 h2 h3 h4 h5 htr hL hs
      obtain ⟨c, p, rec', V'', rd'', L'', hrun, hrest⟩ :=
        ih hb (rec.iter t) V' rd' L' h1 h2 h3 h4 h5 htr' hL' hwk'
      refine ⟨_, _, rec', V'', rd'', L'', .own ⟨hown, fun hi => ?_⟩ hrun, hrest⟩
      have := hi (rec.iter t) (by simp)
      simp [Marking.iter, h5] at this
  obtain ⟨S₀, hS₀, -⟩ := hd.inv.1
  obtain ⟨c, p, rec', V', rd', L', hrun, h1, h2, h3, h4, h5, htr', ⟨S, hS, rfl⟩, he, hwk⟩ :=
    lift _ _ hrE heE (u₀.markRecord hf r M) u₀.g.V u₀.g.rd u₀.g.L rfl rfl rfl rfl rfl
      (Marking.Fresh.tracks ⟨rfl, rfl, rfl, rfl, rfl⟩ _ _) ⟨S₀, hS₀, by simp [RunState.markRecord, markResetLedger]⟩ rfl
  obtain ⟨hfin, hW⟩ := OwnStepM.markSolo_finish (Ψ := Ψ) (Q₀ := Q₀) hd hl hidle hm hw hM h1 h2 h3 h4
    h5 htr' ⟨_, rfl, markResetLedger_resets⟩ he
  have hdE : rec'.done = tE.done := by rw [← hwk]; rfl
  refine ⟨c, p, _, V', rd', _, hrun, hfin, fun rc hrc hb => ?_, hW, S, hS, by rw [hdE]⟩
  simp only [List.mem_append, List.mem_singleton] at hrc
  rcases hrc with h | rfl
  · rw [hidle rc h] at hb; cases hb
  · rw [← hwk]; rfl

/-- **The call's own marking of `r`, run alone, finishes** (forward): from
`u₀`, a state of the discipline, laid out, the call idle and the call
or its caller's frame holding a reference to the object `r`
(`0 < u₀.mine r + hf r`, what the start parks; `OwnStepM.walk` admits a
root borrowed from the caller), whose `MarkSet` `M` (of `isUnshared`) has
no object of `Q`, the start's state (`RunState.markStart`) reaches by
the call's own iterations alone (`MarkSplit.step` as `OwnStepM.walk`,
the call marking throughout; the run's other threads' relation empty,
so no other thread's step) a state `s₁` from
which the finish (`MarkSplit.finish`, an `OwnStepM.walk`) leaves `u₀`
but for its view, bytes and ledger: `u₀`'s view and bytes with the
counts of `M` written (`MarkWrites`, so the heap is `u₀`'s with `M`'s
counts `markMtRc` of theirs), and `u₀`'s ledger with reset corrections
appended (`markResetLedger`). So the call is idle again, its references,
the deletions, the markings and the operations in flight `u₀`'s. -/
theorem GRun.markSoloRun {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat} {o : Obj}
    {M : List Nat} {tE : MarkWalk} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf)
    (hidle : u₀.g.CallIdle) (ho : u₀.g.V.heap r = some o) (hm : 0 < u₀.mine r + hf r)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q₀ x)
    (hrE : MarkRun isUnshared markMtRc (.start u₀.g.V.heap r) tE) (heE : tE.todo = []) :
    ∃ (c₄ p₄ : Nat → Nat) (s₁ : RunState) (V : AllocView) (rd : ByteReader) (K : List InFlight),
      GRun (fun c p a b => OwnStepM A Ψ Q₀ Q hf c p a b ∧ ¬ b.g.CallIdle) (fun _ _ _ _ => False)
        c₄ p₄ (u₀.markStart hf r M) s₁ ∧
      OwnStepM A Ψ Q₀ Q hf (fun _ => 0) (fun _ => 0) s₁
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      (∀ rc ∈ s₁.g.marks, rc.byCall = true → rc.reqs = tE.reqs) ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧ ∀ e ∈ K, ∃ a d, e = .reset a d := by
  obtain ⟨c, p, s₁, V, rd, K, hrun, hfin, hrq, hW, S, -, rfl⟩ :=
    GRun.markSoloRunK (Ψ := Ψ) hd hl hidle ho hm hM hQ hrE heE
  exact ⟨c, p, s₁, V, rd, _, hrun, hfin, hrq, hW, markResetLedger_resets⟩

/-- **The call's own marking of `r`, run alone, finishes**
(`GRun.markSoloRun` along the sequential walk's run,
`markRun_terminates_of`), its own steps protecting `Q`. -/
theorem GRun.markSolo {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat} {o : Obj}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (ho : u₀.g.V.heap r = some o) (hm : 0 < u₀.mine r + hf r)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q x) :
    ∃ (c₄ p₄ : Nat → Nat) (s₁ : RunState) (V : AllocView) (rd : ByteReader) (K : List InFlight),
      GRun (fun c p a b => OwnStep A Ψ Q hf c p a b ∧ ¬ b.g.CallIdle) (fun _ _ _ _ => False)
        c₄ p₄ (u₀.markStart hf r M) s₁ ∧
      OwnStep A Ψ Q hf (fun _ => 0) (fun _ => 0) s₁
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧ ∀ e ∈ K, ∃ a d, e = .reset a d := by
  have hw : IsScalar r → u₀.g.V.heap r = none := fun hs => by
    have := (hl.1.ok ho).1.2.1
    simp only [IsScalar] at hs; omega
  obtain ⟨S, hS, -⟩ := hd.inv.1
  obtain ⟨tE, hrE, heE⟩ := markRun_terminates_of (P := isUnshared) (f := markMtRc)
    (fun _ h => isUnshared_markMtRc h) hS (.inr (by simp [LeanHeap.Live, ho])) hw
    fun c hc o' ho' b hb => (((MarkReach.callAccessible hd hm hc).child hd ho' hb).live_of hd).1
  obtain ⟨c, p, s₁, V, rd, K, hrun, hfin, -, hW, hK⟩ :=
    GRun.markSoloRun (Ψ := Ψ) hd hl hidle ho hm hM hQ hrE heE
  exact ⟨c, p, s₁, V, rd, K, hrun, hfin, hW, hK⟩



/-- **`MarkSegment.solo` with the ledger pinned**: the call's own
`lean_mark_mt(r)` of a private object, run alone, is
a mark segment** (`MarkSegment`'s walk, its own steps protecting `Q₀`, no
other thread's step inside it): from `u₀`, a state of the discipline at
`Q`, laid out, the call idle, `r` unshared and held by the call or its
caller's frame (`0 < u₀.mine r + hf r`), in `lean_mark_mt`'s domain,
whose `MarkSet` `M` is private (none of `Q₀`, reserved by no marking,
reached by no other thread, no deletion and no operation in flight, so
off the deletion list: `OwnStepM.markStart_of_private`'s premises), and a
sequential walk `t` of `r` that finishes (`MarkRun` from the start,
`t.todo = []`): the start (`OwnStepM.markStart_of_private`), the call's
iterations alone and the finish (`GRun.markSoloRunK`) are a segment from
`u₀` with the walk's requests, to `u₀` but for its view, bytes and
ledger, the counts of `M` written (`MarkWrites`) and reset corrections
appended: those `markResetLedger` gives at `u₀` for the walk's marks, in
its order (`t.done`), over a support of `u₀`'s heap. An object of `M` in
`Q \ Q₀` the walk marks: the walk checks
`Q₀` alone (`OwnStepM.walk`, `LentMark`). The fast path is not this
segment's (`MarkSegment`'s first disjunct). -/
theorem MarkSegment.soloK {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat} {o : Obj}
    {M : List Nat} {t : MarkWalk} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf)
    (hidle : u₀.g.CallIdle) (ho : u₀.g.V.heap r = some o) (hu : isUnshared o.1.rc = true)
    (hm : 0 < u₀.mine r + hf r) (hpre : MarkMtPre r u₀.g.V)
    (hMs : MarkSet isUnshared u₀.g.V.heap r M)
    (hQ : ∀ x ∈ M, ¬ Q₀ x) (hR : ∀ x ∈ M, ¬ u₀.g.Reserved x)
    (hOA : ∀ x ∈ M, ¬ OtherAccessible hf u₀ x) (hDA : ∀ x ∈ M, ¬ DelAccess u₀ x)
    (hPR : ∀ x ∈ M, ¬ u₀.g.PendReach x)
    (ht : MarkRun isUnshared markMtRc (.start u₀.g.V.heap r) t) (hte : t.todo = []) :
    ∃ (V : AllocView) (rd : ByteReader) (K : List InFlight),
      MarkSegment A Ψ Q₀ Q hf r t.reqs u₀
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧
      ∃ S, Support u₀.g.V.heap S ∧ K = markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L t.done := by
  obtain ⟨c₄, p₄, s₁, V, rd, K, hrun, hfin, hrq, hW, hK⟩ :=
    GRun.markSoloRunK (Ψ := Ψ) hd hl hidle ho hm hMs hQ ht hte
  have hrun' := hrun.mono (env' := OtherStep A Ψ Q hf) (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim
  have hst := OwnStepM.markStart_of_private (Ψ := Ψ) (Q₀ := Q₀) hd hl hidle ho hu hm hMs hpre
    fun x hx => ⟨hQ x hx, hOA x hx, hDA x hx, hR x hx, hPR x hx⟩
  refine ⟨V, rd, K, ⟨hidle, hidle, .inr ⟨_, _, _, _, _, _, u₀.markStart hf r M, s₁, hst,
    fun hi => ?_, ⟨u₀.markRecord hf r M, by simp [RunState.markStart], rfl, rfl⟩, hrun', hfin,
    hrq⟩⟩, hW, hK⟩
  have := hi (u₀.markRecord hf r M) (by simp [RunState.markStart])
  simp [RunState.markRecord] at this


/-- **The call's own `lean_mark_mt(r)` of a private object, run alone, is
a mark segment** (`MarkSegment`'s walk, its own steps protecting `Q₀`, no
other thread's step inside it): from `u₀`, a state of the discipline at
`Q`, laid out, the call idle, `r` unshared and held by the call or its
caller's frame (`0 < u₀.mine r + hf r`), in `lean_mark_mt`'s domain,
whose `MarkSet` `M` is private (none of `Q₀`, reserved by no marking,
reached by no other thread, no deletion and no operation in flight, so
off the deletion list: `OwnStepM.markStart_of_private`'s premises), and a
sequential walk `t` of `r` that finishes (`MarkRun` from the start,
`t.todo = []`): the start (`OwnStepM.markStart_of_private`), the call's
iterations alone and the finish (`GRun.markSoloRun`) are a segment from
`u₀` with the walk's requests, to `u₀` but for its view, bytes and
ledger, the counts of `M` written (`MarkWrites`) and reset corrections
appended. An object of `M` in `Q \ Q₀` the walk marks: the walk checks
`Q₀` alone (`OwnStepM.walk`, `LentMark`). The fast path is not this
segment's (`MarkSegment`'s first disjunct). -/
theorem MarkSegment.solo {Q₀ Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat} {o : Obj}
    {M : List Nat} {t : MarkWalk} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf)
    (hidle : u₀.g.CallIdle) (ho : u₀.g.V.heap r = some o) (hu : isUnshared o.1.rc = true)
    (hm : 0 < u₀.mine r + hf r) (hpre : MarkMtPre r u₀.g.V)
    (hMs : MarkSet isUnshared u₀.g.V.heap r M)
    (hQ : ∀ x ∈ M, ¬ Q₀ x) (hR : ∀ x ∈ M, ¬ u₀.g.Reserved x)
    (hOA : ∀ x ∈ M, ¬ OtherAccessible hf u₀ x) (hDA : ∀ x ∈ M, ¬ DelAccess u₀ x)
    (hPR : ∀ x ∈ M, ¬ u₀.g.PendReach x)
    (ht : MarkRun isUnshared markMtRc (.start u₀.g.V.heap r) t) (hte : t.todo = []) :
    ∃ (V : AllocView) (rd : ByteReader) (K : List InFlight),
      MarkSegment A Ψ Q₀ Q hf r t.reqs u₀
        { u₀ with g := { u₀.g with V := V, rd := rd, L := u₀.g.L ++ K } } ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd ∧ ∀ e ∈ K, ∃ a d, e = .reset a d := by
  obtain ⟨V, rd, K, hS, hW, S, -, rfl⟩ :=
    MarkSegment.soloK (Ψ := Ψ) hd hl hidle ho hu hm hpre hMs hQ hR hOA hDA hPR ht hte
  exact ⟨V, rd, _, hS, hW, markResetLedger_resets⟩

/-- `OwnStepM.markSolo_iter` at one protected set (`OwnStep`). -/
theorem OwnStep.markSolo_iter {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : 0 < u₀.mine r + hf r) (hw : IsScalar r → u₀.g.V.heap r = none)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q x)
    {rec : Marking} {V : AllocView} {rd : ByteReader} {L : List InFlight}
    (hroot : rec.root = r) (hres : rec.res = M) (hfl : rec.failed = false)
    (hpk : rec.parked = fun q => u₀.mine q + hf q) (hby : rec.byCall = true)
    (htr : rec.Tracks u₀.g.V u₀.g.rd V rd)
    (hL : ∃ K, L = u₀.g.L ++ K ∧ ∀ e ∈ K, ∃ a d, e = .reset a d)
    {t : MarkWalk} (hst : MarkStep isUnshared markMtRc (rec.walk V.heap) t) :
    ∃ V' rd' L', OwnStep A Ψ Q hf (fun _ => 0) (fun _ => 0)
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
        { u₀ with
          g := { u₀.g with V := V', rd := rd', L := L', marks := u₀.g.marks ++ [rec.iter t] } } ∧
      (rec.iter t).Tracks u₀.g.V u₀.g.rd V' rd' ∧ (rec.iter t).walk V'.heap = t ∧
      ∃ K, L' = u₀.g.L ++ K ∧ ∀ e ∈ K, ∃ a d, e = .reset a d :=
  OwnStepM.markSolo_iter hd hl hidle hm hw hM hQ hroot hres hfl hpk hby htr hL hst

/-- `OwnStepM.markSolo_iterK` at one protected set (`OwnStep`). -/
theorem OwnStep.markSolo_iterK {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : 0 < u₀.mine r + hf r) (hw : IsScalar r → u₀.g.V.heap r = none)
    (hM : MarkSet isUnshared u₀.g.V.heap r M) (hQ : ∀ x ∈ M, ¬ Q x)
    {rec : Marking} {V : AllocView} {rd : ByteReader} {L : List InFlight}
    (hroot : rec.root = r) (hres : rec.res = M) (hfl : rec.failed = false)
    (hpk : rec.parked = fun q => u₀.mine q + hf q) (hby : rec.byCall = true)
    (htr : rec.Tracks u₀.g.V u₀.g.rd V rd)
    (hL : ∃ S, Support u₀.g.V.heap S ∧
      L = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L rec.done)
    {t : MarkWalk} (hst : MarkStep isUnshared markMtRc (rec.walk V.heap) t) :
    ∃ V' rd' L', OwnStep A Ψ Q hf (fun _ => 0) (fun _ => 0)
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
        { u₀ with
          g := { u₀.g with V := V', rd := rd', L := L', marks := u₀.g.marks ++ [rec.iter t] } } ∧
      (rec.iter t).Tracks u₀.g.V u₀.g.rd V' rd' ∧ (rec.iter t).walk V'.heap = t ∧
      ∃ S, Support u₀.g.V.heap S ∧
        L' = u₀.g.L ++ markResetLedger u₀.g.V.heap S u₀.g.held u₀.g.L (rec.iter t).done :=
  OwnStepM.markSolo_iterK hd hl hidle hm hw hM hQ hroot hres hfl hpk hby htr hL hst

/-- `OwnStepM.markSolo_finish` at one protected set (`OwnStep`). -/
theorem OwnStep.markSolo_finish {Q : Nat → Prop} {hf : Nat → Nat} {u₀ : RunState} {r : Nat}
    {M : List Nat} (hd : Discipline Q hf u₀) (hl : u₀.Laid A hf) (hidle : u₀.g.CallIdle)
    (hm : 0 < u₀.mine r + hf r) (hw : IsScalar r → u₀.g.V.heap r = none)
    (hM : MarkSet isUnshared u₀.g.V.heap r M)
    {rec : Marking} {V : AllocView} {rd : ByteReader} {L : List InFlight}
    (hroot : rec.root = r) (hres : rec.res = M) (hfl : rec.failed = false)
    (hpk : rec.parked = fun q => u₀.mine q + hf q) (hby : rec.byCall = true)
    (htr : rec.Tracks u₀.g.V u₀.g.rd V rd)
    (hL : ∃ K, L = u₀.g.L ++ K ∧ ∀ e ∈ K, ∃ a d, e = .reset a d) (he : rec.todo = []) :
    OwnStep A Ψ Q hf (fun _ => 0) (fun _ => 0)
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L, marks := u₀.g.marks ++ [rec] } }
        { u₀ with g := { u₀.g with V := V, rd := rd, L := L } } ∧
      MarkWrites M markMtRc u₀.g.V u₀.g.rd V rd :=
  OwnStepM.markSolo_finish hd hl hidle hm hw hM hroot hres hfl hpk hby htr hL he

end LeanObjectModel
