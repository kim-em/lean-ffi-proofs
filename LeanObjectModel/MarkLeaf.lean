/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallRules
public import LeanObjectModel.RuntimeFacts

/-!
# A call's own `lean_mark_mt` of a leaf object (S2)

The walk of `lean_mark_mt(c)` from an object `c` that pushes no word
(`ObjBody.markPushList`: a constructor with no fields, say) and whose
count `is_unshared` accepts is one iteration: it writes `markMtRc` of
`c`'s count over `c`'s count word, makes no growth request, and marks
`c` alone (`MarkSet`). So a code that marks such an object it holds and
returns it, its arguments' references being exactly the result's, meets
the sequential contract at every entry (`SCallPost.markLeaf`), whatever
the rest of the heap: the mark event's conditions (`IRun.mark`), its
whole-view result (`MarkMtResult`, `CallEvent.Seq`) and its demand
(none, `ICallObs.demand`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- The view after marking the leaf `c`. -/
abbrev AllocView.markLeaf (V : AllocView) (c : Nat) : AllocView :=
  { V with heap := V.heap.markRc [c] markMtRc }

section MarkLeaf

variable {H : LeanHeap} {V : AllocView} {rd : ByteReader} {c : Nat} {o : Obj}

/-- A leaf at an unshared count is its marking's whole set. -/
theorem markSet_leaf (ho : H c = some o) (hu : isUnshared o.1.rc = true) (hr : o.2.refs = []) :
    MarkSet isUnshared H c [c] where
  nodup := by simp
  sound := fun c' hc' => by
    rw [List.mem_singleton] at hc'; subst hc'; exact .root ho hu
  root := fun _ _ _ => List.mem_singleton_self c
  closed := fun c' hc' o' ho' b hb => by
    rw [List.mem_singleton] at hc'; subst hc'
    rw [ho] at ho'; cases ho'; rw [hr] at hb; cases hb

/-- Marking the leaf writes its count word and nothing else. -/
theorem markWrites_leaf (ho : V.heap c = some o) :
    MarkWrites [c] markMtRc V rd (V.markLeaf c) (writeBytes rd c (rcBytes (markMtRc o.1.rc))) := by
  refine ⟨rfl, fun x hx => writeBytes_writesOnly _ c _ x ?_, fun c' hc' o' ho' => ?_⟩
  · rcases hx c (List.mem_singleton_self _) with h | h
    · exact .inl h
    · exact .inr (by simpa [rcBytes] using h)
  · rw [List.mem_singleton] at hc'; subst hc'
    rw [ho] at ho'; cases ho'
    exact writeBytes_bytesAt _ _ _

/-- The precondition of marking a live leaf that is no external object. -/
theorem markMtPre_leaf (ho : V.heap c = some o) (hu : isUnshared o.1.rc = true)
    (hr : o.2.refs = []) (hx : ∀ sz fs, o.2 ≠ .sealed .external sz fs) : MarkMtPre c V := by
  refine ⟨.inr (by unfold LeanHeap.Live; rw [ho]; rfl), fun M hM c' hc' o' ho' sz fs => ?_⟩
  have := ((markSet_leaf ho hu hr).mem_iff hM c').mpr hc'
  rw [List.mem_singleton] at this; subst this
  rw [ho] at ho'; cases ho'; exact hx sz fs

/-- The walk's one iteration, from the leaf to an empty worklist. -/
theorem markRet_leaf (ho : V.heap c = some o) (hns : ¬ IsScalar c) (hu : isUnshared o.1.rc = true)
    (hp : o.2.markPushList = []) :
    MarkRet V.heap rd c [] (V.markLeaf c).heap (writeBytes rd c (rcBytes (markMtRc o.1.rc))) := by
  have hst : MarkStep isUnshared markMtRc (MarkWalk.start V.heap c)
      ⟨V.heap.setRc c (markMtRc o.1.rc), [], markWorklistInline, [], [c]⟩ := by
    have h := MarkStep.mark (P := isUnshared) (f := markMtRc) (s := MarkWalk.start V.heap c)
      (x := c) (rest := []) (o := o) rfl hns ho hu
    rw [hp] at h; exact h
  refine ⟨_, .step hst (.refl _), rfl, rfl, fun c' hc' => ?_, fun c' hc' o' ho' => ?_,
    fun c' hc' o' ho' y h1 h2 => ?_⟩
  · change c' ∈ [c] at hc'
    rw [List.mem_singleton] at hc'; subst hc'
    simp [LeanHeap.markRc, LeanHeap.setRc, ho]
  · change c' ∈ [c] at hc'
    rw [List.mem_singleton] at hc'; subst hc'
    rw [ho] at ho'; cases ho'
    exact writeBytes_bytesAt _ _ _
  · change c' ∈ [c] at hc'
    rw [List.mem_singleton] at hc'
    rw [hc'] at h1
    exact writeBytes_writesOnly _ c _ y (.inr (by simpa [rcBytes] using h1))

/-- **A code that marks a leaf it holds and returns it** meets the
sequential contract at any entry (`SCallPost`): its one event the call's
`lean_mark_mt(c)`, in the contract's domain (`IRun.mark`) with its
whole-view result (`CallEvent.Seq`), its result `c` with the references
its arguments held (`argRefs args = resultRefs c`). -/
theorem SCallPost.markLeaf {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    (ho : V.heap c = some o) (hns : ¬ IsScalar c) (hc : c < addrSpace)
    (hu : isUnshared o.1.rc = true) (hr : o.2.refs = []) (hp : o.2.markPushList = [])
    (hx : ∀ sz fs, o.2 ≠ .sealed .external sz fs) (hargs : argRefs args = resultRefs c) :
    SCallPost E G P args V rd
      ⟨[.mark c [] (V.markLeaf c) (writeBytes rd c (rcBytes (markMtRc o.1.rc)))], none⟩
      (.ok (c, V.markLeaf c, writeBytes rd c (rcBytes (markMtRc o.1.rc)))) := by
  have hheld : 0 < (CallState.entry args V rd).held c := by
    show 0 < argRefs args c
    rw [hargs]; simp [resultRefs, hns]
  refine ⟨⟨hc, rfl, _, .mark (.inr hheld) hc (markMtPre_leaf ho hu hr hx) (fun h => ?_)
    (markRet_leaf ho hns hu hp) (.nil _), rfl, rfl, hargs, rfl, rfl⟩,
    ⟨⟨[c], markSet_leaf ho hu hr, markWrites_leaf ho⟩, trivial⟩, fun e he => by cases he⟩
  rcases h with h | ⟨o', ho', hu'⟩
  · exact absurd h hns
  · have ho' : V.heap c = some o' := ho'
    rw [ho] at ho'; cases ho'; rw [hu] at hu'; cases hu'

/-- Its demand: none (no operation, and the walk makes no growth request). -/
theorem ICallObs.demand_markLeaf (s : CallState) (V' : AllocView) (rd' : ByteReader) :
    (⟨[.mark c [] V' rd'], none⟩ : ICallObs).demand s = 0 := by
  simp [ICallObs.demand, ICallObs.requests, CallEvent.requests, CallEvent.request]

end MarkLeaf

end LeanObjectModel
