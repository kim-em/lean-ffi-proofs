/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps

/-!
# The shared closure invariant (milestone 5)

A shared object (multi-threaded or persistent) off the deletion list and
no marking's has its owning edges (`stale` ones excluded) only to shared
objects (`GState.SharedClosed`). Every step of the other threads keeps it
(`EnvStep.sharedClosed`), and so does every step of the call's own
(`OwnStepM.sharedClosed`): what a step leaves shared was shared before it
(`EnvStep.shared_fwd`), and an owning edge is to an allocated object
(the global invariant: an address without an object is `Unreferenced`).
A source a step creates or changes is one a marking publishes
(`EnvMark`, whose marked set is closed, `EnvMark.closed`; a split
marking's `finish`, whose frontier is checked, its marked objects shared
by count, `Discipline.markedShared`), a slot write's into a shared
object, which stores only shared references, or an assumed step's fresh
object, holding only shared ones, or a get window's close, restoring a
ref's saved word, shared; every other step keeps a shared object's body,
or changes an unshared object's alone (a window's open nulls a ref's slot). The invariant is
stated here at the level of `GState`, its one further premise the
discipline's `markedShared`; it is not yet a field of `Discipline`.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile} {Ψ : RetPolicy}

/-- **What a shared object owns is shared** (not trusted: a proof device,
to become a field of `Discipline`): a shared object (`isUnshared` false:
multi-threaded or persistent) off the deletion list and no marking's has
each owning edge, an edge to `x` beyond its `stale` entries to `x`, to an
allocated shared object. Three exclusions, each needed:
(i) a marked source: a walk in progress (`MarkSplit.step`) writes the
popped object's count shared and then pushes its unshared children, so a
marked object's children may be unshared until the walk reaches them, and
a failed record (`MarkSplit.fail`) keeps such marks;
(ii) a source on the deletion list: a failed record's marked object, its
children unshared, enters the deletion list (`MarkCleanup.spendDel`,
`EnvStep.del`), and its mark goes (`Marking.unmark`);
(iii) `stale` edges: a slot a deletion already dropped stays in its
object as a `stale` entry, whose target may be freed and its address
adopted again at count 1 (`AllocStep.adopt`). -/
def GState.SharedClosed (g : GState) : Prop :=
  ∀ y oy x, g.V.heap y = some oy → isUnshared oy.1.rc = false → y ∉ g.D → ¬ g.Marked y →
    g.L.count (.stale y x) < oy.2.refs.count x →
    ∃ ox, g.V.heap x = some ox ∧ isUnshared ox.1.rc = false

/-- An owning edge is to an allocated object: an address without an object
is `Unreferenced`, every edge to it a `stale` entry. -/
theorem GState.Inv.owning_live {s : GState} (hinv : s.Inv) {y x : Nat} {oy : Obj}
    (hy : s.V.heap y = some oy) (hlt : s.L.count (.stale y x) < oy.2.refs.count x) :
    ∃ ox, s.V.heap x = some ox := by
  cases hx : s.V.heap x with
  | some ox => exact ⟨ox, rfl⟩
  | none =>
    have := (hinv.1.unref (.inr hx)).2.2 y oy hy
    omega

/-- **A step keeps the shared closure** when it keeps shared objects shared
and each owning edge of a shared source after it, off the deletion list
and unmarked, is to an object shared before it or after it, or was an
owning edge of the same source before it, shared, off the list and
unmarked: an owning edge after the step is to an allocated object (the
global invariant after it, `GState.Inv.owning_live`). -/
theorem GState.SharedClosed.of_src {s s' : GState} (hS : s.SharedClosed) (hinv' : s'.Inv)
    (hfwd : ∀ x o o', s.V.heap x = some o → s'.V.heap x = some o' → isUnshared o.1.rc = false →
      isUnshared o'.1.rc = false)
    (hsrc : ∀ y oy' x, s'.V.heap y = some oy' → isUnshared oy'.1.rc = false → y ∉ s'.D →
      ¬ s'.Marked y → s'.L.count (.stale y x) < oy'.2.refs.count x →
      (∃ ox, s.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∨
      (∃ ox', s'.V.heap x = some ox' ∧ isUnshared ox'.1.rc = false) ∨
      ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ y ∉ s.D ∧ ¬ s.Marked y ∧
        s.L.count (.stale y x) < oy.2.refs.count x) :
    s'.SharedClosed := by
  intro y oy' x hy hu hyD hym hlt
  obtain ⟨ox', hx'⟩ := hinv'.owning_live hy hlt
  rcases hsrc y oy' x hy hu hyD hym hlt with ⟨ox, hx, hux⟩ | h2 | ⟨oy, hy₀, hu₀, hyD₀, hym₀, hlt₀⟩
  · exact ⟨ox', hx', hfwd x ox ox' hx hx' hux⟩
  · exact h2
  · obtain ⟨ox, hx, hux⟩ := hS y oy x hy₀ hu₀ hyD₀ hym₀ hlt₀
    exact ⟨ox', hx', hfwd x ox ox' hx hx' hux⟩

/-- A source a step keeps, with its body, its count shared, off the
deletion list, unmarked and its `stale` entries not fewer, had the owning
edge before it. -/
theorem GState.SharedClosed.src_kept {s s' : GState} {y x : Nat} {oy oy' : Obj}
    (hy : s.V.heap y = some oy) (hb : oy'.2 = oy.2) (hu : isUnshared oy.1.rc = false)
    (hyD : y ∉ s.D) (hym : ¬ s.Marked y)
    (hst : s.L.count (.stale y x) ≤ s'.L.count (.stale y x))
    (hlt : s'.L.count (.stale y x) < oy'.2.refs.count x) :
    (∃ ox, s.V.heap x = some ox ∧ isUnshared ox.1.rc = false) ∨
      (∃ ox', s'.V.heap x = some ox' ∧ isUnshared ox'.1.rc = false) ∨
      ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ y ∉ s.D ∧ ¬ s.Marked y ∧
        s.L.count (.stale y x) < oy.2.refs.count x :=
  .inr (.inr ⟨oy, hy, hu, hyD, hym, by rw [hb] at hlt; omega⟩)

/-- A primitive's shared object after it was there before it, shared
(`Prim.noNewShared`), with its body (`RCMove`) and its `stale` entries
(`LedgerStep.stale`). -/
theorem EnvPrim.shared_src {c p : Nat → Nat} {s t : GState} (hp : EnvPrim A c p s t) {y : Nat}
    {oy' : Obj} (hy : t.V.heap y = some oy') (hu : isUnshared oy'.1.rc = false) :
    ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ oy'.2 = oy.2 ∧
      ∀ x, t.L.count (.stale y x) = s.L.count (.stale y x) := by
  obtain ⟨fresh, hmv⟩ := hp.1.rcMove
  obtain ⟨oy, hy₀, hu₀⟩ := hp.1.noNewShared y oy' hy hu
  exact ⟨oy, hy₀, hu₀, by rw [(hmv.2.2 y oy oy' hy₀ hy).1],
    fun x => (hp.1.ledger (R := fun _ => False)).stale (by rw [hy]; rfl) x⟩

/-- A deletion's step's shared object off the deletion list after it was
there before it, shared (`isUnshared_decRef_eq`), off the list
(`DelStep.D_back`), with its body, and its `stale` entries not more
(`LedgerStepD.stale_le`). -/
theorem DelStep.shared_src {c : Nat → Nat} {s s' : GState} (hd : DelStep A c s s')
    (hsh : s.DelShape) {y : Nat} {oy' : Obj} (hy : s'.V.heap y = some oy')
    (hu : isUnshared oy'.1.rc = false) (hyD : y ∉ s'.D) :
    ∃ oy, s.V.heap y = some oy ∧ isUnshared oy.1.rc = false ∧ oy'.2 = oy.2 ∧ y ∉ s.D ∧
      ∀ x, s.L.count (.stale y x) ≤ s'.L.count (.stale y x) := by
  have hyD₀ : y ∉ s.D := fun hm => by rw [hd.D_back hm hyD] at hy; cases hy
  have hst : ∀ x, s.L.count (.stale y x) ≤ s'.L.count (.stale y x) :=
    fun x => (hd.ledger hsh).1.stale_le (by rw [hy]; rfl) x
  rcases hd.heap y with e | ⟨o, rc', ho, ho', hdec⟩ | e
  · rw [e] at hy; exact ⟨oy', hy, hu, rfl, hyD₀, hst⟩
  · rw [ho'] at hy; cases hy
    exact ⟨o, ho, (isUnshared_decRef_eq hdec).symm.trans hu, rfl, hyD₀, hst⟩
  · rw [e] at hy; cases hy

/-- **Another thread's step keeps the shared closure.** A primitive, a
deletion's step, an allocator's step, an operation in flight's, a failed
marking's cleanup and a split marking's step that publishes nothing keep
every shared source's body and its `stale` entries (or grow the latter),
and share nothing new but what a marking marks, so excluded; a slot
action and an update change unshared objects alone; a slot write into a
shared object stores only references to shared ones (`EnvStep.write`'s
publication premise), as does an assumed step's fresh object; a
marking's sources are closed (`EnvMark.closed`); a split marking's
`finish` publishes objects whose references it marked, shared by count
(`hms`, the discipline's `markedShared`), or are shared already; and a get
window's step changes a shared ref's slot alone, `getOpen` to null, no
edge, `getClose` back to its saved word, shared (`getClose`'s premise). -/
theorem EnvStep.sharedClosed {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : GState}
    (h : EnvStep A Ψ Q hf c p s s') (hinv : s.Inv) (hsh : s.DelShape)
    (hms : ∀ x, s.Marked x → ∃ o, s.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hS : s.SharedClosed) : s'.SharedClosed := by
  have hinv' := h.inv hinv hsh
  refine hS.of_src hinv' (fun x o o' ho ho' hu => h.shared_fwd ho ho' hu) ?_
  intro y oy' x hy hu hyD hym hlt
  cases h with
  | prim hp =>
    obtain ⟨oy, hy₀, hu₀, hb, hst⟩ := hp.shared_src hy hu
    exact GState.SharedClosed.src_kept hy₀ hb hu₀ (by rw [← hp.2.2.1]; exact hyD)
      (fun hm => hym (GState.marked_of_eq hp.marks hm)) (Nat.le_of_eq (by rw [hst])) hlt
  | @mark M _ _ hm _ hD _ hst₀ _ _ _ hmk =>
    by_cases hyM : y ∈ M
    · obtain ⟨oy, hy₀⟩ := Option.isSome_iff_exists.mp (hm.closed.1 y hyM)
      have hb := hm.body hy₀ hy
      have hlt₀ : s.L.count (.stale y x) < oy.2.refs.count x := by
        rw [hst₀ y hyM x, ← hb]; omega
      obtain ⟨ox, hx⟩ := hinv.owning_live hy₀ hlt₀
      rcases hm.closed.2 y hyM oy hy₀ x (List.count_pos_iff.mp (by omega)) ox hx with hxM | hux
      · obtain ⟨ox', hx'⟩ := hinv'.owning_live hy hlt
        refine .inr (.inl ⟨ox', hx', ?_⟩)
        rcases hm.heap with e | e <;> rw [e] at hx' <;>
          obtain ⟨o₀, -, -, -, -, -, hrc⟩ := LeanHeap.markRc_some hx' <;> rw [hrc, ite_eq_left hxM]
        · exact isUnshared_markMtRc_false _
        · rfl
      · exact .inl ⟨ox, hx, hux⟩
    · have e := hm.heap_eq hyM
      have hst := hm.ledgerReset.stale (by rw [hy]; rfl) x
      rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm' => hym (GState.marked_of_eq hmk hm')) (Nat.le_of_eq (by rw [hst])) hlt
  | assumed _ hchg _ _ _ hL hD _ _ _ _ _ hrc hfresh _ _ _ _ hmk =>
    rcases Option.eq_none_or_eq_some (s.V.heap y) with hy₀ | ⟨oy, hy₀⟩
    · obtain ⟨-, hch⟩ := hfresh y oy' hy₀ hy
      obtain ⟨oz, hz, huz, -, -⟩ := hch x (by omega)
      exact .inr (.inl ⟨oz, hz, huz⟩)
    ·
      by_cases e : s'.V.heap y = s.V.heap y
      · rw [e, hy₀] at hy; cases hy
        exact GState.SharedClosed.src_kept hy₀ rfl hu (by rw [← hD]; exact hyD)
          (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hL])) hlt
      · rcases hchg y e with hn | ⟨⟨o, ho, h1⟩, -⟩
        · rw [hy₀] at hn; cases hn
        · rw [hy₀] at ho; cases ho
          rw [hrc y _ oy' hy₀ hy, h1] at hu; cases hu
  | @write _ _ _ _ xw o b hx _ _ _ _ hV hc _ _ _ hst₀ hL hD _ hpub _ _ _ _ _ hmk =>
    have hH : s'.V.heap = s.V.heap.set xw (o.1, b) := by rw [hV]
    rw [hH] at hy
    by_cases e : y = xw
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hy
      subst hy
      rw [hL, hst₀ x] at hlt
      obtain ⟨ox, hx, hux, -⟩ := hpub hu x (by rw [hc x]; exact hlt)
      exact .inl ⟨ox, hx, hux⟩
    · simp only [LeanHeap.set, e, ite_false] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hL])) hlt
  | del hd _ _ hmk =>
    obtain ⟨oy, hy₀, hu₀, hb, hyD₀, hst⟩ := hd.shared_src hsh hy hu hyD
    exact GState.SharedClosed.src_kept hy₀ hb hu₀ hyD₀
      (fun hm => hym (GState.marked_of_unmark hmk hm hyD)) (hst x) hlt
  | alloc ha hmk =>
    rcases ha.heap y with e | ⟨-, o, ho, hrc, -⟩ | ⟨-, -, e, -⟩
    · rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← ha.kept.2.1]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [ha.kept.1])) hlt
    · rw [ho] at hy; cases hy; rw [hrc] at hu; cases hu
    · rw [e] at hy; cases hy
  | @slot _ _ _ _ ys o o' _ ha _ _ _ hg hV _ _ hD _ _ _ _ _ _ hmk =>
    by_cases e : y = ys
    · subst e
      rw [hV] at hy; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hy
      subst hy
      rw [ha.rc, hg.unshared] at hu; cases hu
    · rw [hV] at hy; simp only [LeanHeap.set, e, ite_false] at hy
      have hst := ha.count_other (x := .stale y x) fun z hz => e (InFlight.stale.inj hz).1
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hst])) hlt
  | walk hw =>
    rcases hw.marked with ⟨N, hW, hNm, hmf⟩ | ⟨i, r, hi, -, -, hfin, hV, -, hL, hmk⟩
    · have e := hW.heap_eq (fun hm => hym (hNm y hm))
      have hst := hW.ledgerReset.stale (by rw [hy]; rfl) x
      rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hw.kept.1]; exact hyD)
        (fun hm => hym (hmf y hm)) (Nat.le_of_eq (by rw [hst])) hlt
    · rw [hV] at hy
      by_cases hyr : y ∈ r.done
      · obtain ⟨o, ho, -, -, hrefs⟩ := hfin y hyr
        rw [ho] at hy; cases hy
        rcases hrefs x (List.count_pos_iff.mp (by omega)) with hxd | ⟨⟨ox, hx, hux⟩, -, -⟩
        · obtain ⟨ox, hx, hux⟩ := hms x ⟨r, List.mem_of_getElem? hi, hxd⟩
          exact .inl ⟨ox, hx, hux⟩
        · exact .inl ⟨ox, hx, hux⟩
      · have hym₀ : ¬ s.Marked y := fun hm => by
          rcases Marking.mem_done_eraseIdx hi hm with h' | h'
          · exact hym (by unfold GState.Marked; rw [hmk]; exact h')
          · exact hyr h'
        exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hw.kept.1]; exact hyD) hym₀
          (Nat.le_of_eq (by rw [hL])) hlt
  | @update _ _ _ _ yu o o' hup =>
    by_cases e : y = yu
    · subst e
      rw [hup.heap_y] at hy; cases hy
      rw [hup.act.rc, hup.guard.unshared] at hu; cases hu
    · rw [hup.heap_ne e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hup.D]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hup.marks hm)) (Nat.le_of_eq (by rw [hup.ledger])) hlt
  | cleanup hc =>
    have hym₀ : ¬ s.Marked y := fun hm => hym ((hc.marked).2 hm hyD)
    cases hc with
    | spendLive _ _ _ hp =>
      obtain ⟨oy, hy₀, hu₀, hb, hst⟩ := hp.shared_src hy hu
      exact GState.SharedClosed.src_kept hy₀ hb hu₀ (by rw [← hp.2.2.1]; exact hyD) hym₀
        (Nat.le_of_eq (hst x).symm) hlt
    | spendDel _ _ _ hd =>
      obtain ⟨oy, hy₀, hu₀, hb, hyD₀, hst⟩ := hd.shared_src hsh hy hu hyD
      exact GState.SharedClosed.src_kept hy₀ hb hu₀ hyD₀ hym₀ (hst x) hlt
    | release _ _ _ _ e =>
      subst e
      exact GState.SharedClosed.src_kept hy rfl hu hyD hym₀ (Nat.le_refl _) hlt
    | erase _ _ _ _ _ e =>
      subst e
      exact GState.SharedClosed.src_kept hy rfl hu hyD hym₀ (Nat.le_refl _) hlt
  | pending hp =>
    obtain ⟨hD, -, -, -, hmk⟩ := hp.kept
    have hst := hp.ledger.1.count_eq (InFlight.untouched_stale y x)
    rcases hp.heap_cases y with e | ⟨hd, cap, xs, a, -, h2, hrc⟩ | ⟨o, r, h1, h2, hr⟩ |
        ⟨hd, size, v, v', -, h2, -, hv⟩
    · rw [e] at hy
      exact GState.SharedClosed.src_kept hy rfl hu (by rw [← hD]; exact hyD)
        (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hst])) hlt
    · rw [h2] at hy; cases hy; simp [isUnshared, hrc] at hu
    · rw [h2] at hy; cases hy
      cases hu₀ : isUnshared o.1.rc with
      | true => rw [hr hu₀] at hu; cases hu
      | false =>
        exact GState.SharedClosed.src_kept h1 rfl hu₀ (by rw [← hD]; exact hyD)
          (fun hm => hym (GState.marked_of_eq hmk hm)) (Nat.le_of_eq (by rw [hst])) hlt
    · rw [h2] at hy; cases hy
      rcases hv with rfl | ⟨-, hv0, hpt⟩
      · rw [ObjBody.ref_null_refs_count] at hlt; omega
      · rw [ObjBody.ref_refs_count hv0] at hlt
        split at hlt
        · next e =>
          obtain ⟨rfl, hs⟩ := e
          obtain ⟨-, ow, hw, huw, -⟩ := hpt hs
          exact .inl ⟨ow, hw, huw⟩
        · omega

/-- **The call's own steps keep the shared closure**: each is an `EnvStep`
(`OwnStepM.envStep_some`, `EnvStep.sharedClosed`). -/
theorem OwnStepM.sharedClosed {Q Qm : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStepM A Ψ Q Qm hf c p s s') (hinv : s.g.Inv) (hsh : s.g.DelShape)
    (hms : ∀ x, s.g.Marked x → ∃ o, s.g.V.heap x = some o ∧ isUnshared o.1.rc = false)
    (hS : s.g.SharedClosed) : s'.g.SharedClosed :=
  let ⟨_, he⟩ := h.envStep_some; he.sharedClosed hinv hsh hms hS

end LeanObjectModel
