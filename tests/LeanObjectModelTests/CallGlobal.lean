/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.ClosureGlobal

/-!
# A call's operations over the global invariant: non-vacuity

The run theorem and the one-step lemmas of `CallGlobal.lean`, and the
shared release of `ClosureGlobal.lean` with a ledger entry from the
closure, at a frozen count, where each skip is recorded and needed:
- a call dropping a capture at `LEAN_RC_STICKY`, from a ledger with an
  earlier skipped increment of it (`CallGlobal.entry`,
  `CallPost.globalInv`): every `TraceSkips` of the run is exactly the
  drop's `skippedDrop`, the invariant needs it, and neither it nor the
  earlier skip names an object a later drop frees;
- `DecEach` of the capture and a tagged scalar, and the owned
  `lean_thunk_get_own` of a forced thunk whose value is frozen, each
  with exactly its one skip, which the invariant needs;
- the release of a shared closure with a `stale` edge from itself to a
  frozen fixed argument: for any run, the increment appends exactly one
  `skippedInc` after the `stale` entry, which stays; a run leaves the
  closure alive.
-/

namespace LeanObjectModelTests.CallGlobal

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## A call dropping a capture at a frozen count -/

/-- A multi-threaded object at `LEAN_RC_STICKY`, in the frozen band:
its raw count is tracked, its logical one is not. -/
def frozenObj : Obj := (⟨Layout.rcSticky, 8, 0, 0⟩, .ctor [] [])

/-- Its raw count. -/
def N : Nat := (-Layout.rcSticky).toNat

def frozenList : List (Nat × Obj) := [(0x40, frozenObj)]

def frozenView : AllocView := ⟨.ofList frozenList, [], [(0x40, 8)]⟩

/-- An earlier increment of the object skipped (its count frozen): the
count is one below the references, `N` the caller's and one the
call's. -/
def frozenL : List InFlight := [.skippedInc 0x40]

/-- The references outside the call: the caller's `N`. -/
def frozenExt : Nat → Nat := heldOf [(0x40, N)]

theorem frozenView_heap {c : Nat} {o : Obj} (h : frozenView.heap c = some o) :
    c = 0x40 ∧ o = frozenObj := by
  simp only [frozenView, frozenList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

theorem frozen_untracked : (rcKind frozenObj.1.rc).logical = none := by decide

theorem frozen_held :
    (fun q => frozenExt q + argRefs [0x40, box 1] q) = heldOf [(0x40, N + 1)] := funext fun q => by
  by_cases h : q = 0x40
  · subst h; decide
  · have hb : (q == 0x40) = false := by simpa using h
    by_cases hs : IsScalar q
    · simp [frozenExt, heldOf, argRefs, List.lookup, hb, hs]
    · have hq : q ≠ box 1 := fun e => hs (e ▸ box_isScalar 1)
      have hm : q ∉ [0x40, box 1] := by simp [h, hq]
      simp [frozenExt, heldOf, argRefs, List.lookup, hb, hs, List.count_eq_zero_of_not_mem hm]

theorem frozen_inv :
    GlobalInv frozenView (fun q => frozenExt q + argRefs [0x40, box 1] q) frozenL [] := by
  rw [frozen_held]
  exact ⟨globalCount_of_check (l := frozenList) (by decide), fun _ h => nomatch h⟩

/-- The entry state of the call: the ledger's skip is about an object
the call reads, but at an untracked count. -/
theorem frozen_entry (rd : ByteReader) :
    CallGlobal (fun _ => False) frozenExt frozenL [] (CallState.entry [0x40, box 1] frozenView rd) [] :=
  CallGlobal.entry frozen_inv
    (fun c o ho => by obtain ⟨rfl, rfl⟩ := frozenView_heap ho; exact ⟨by unfold RcRange; decide, by decide⟩)
    (fun _ h => h.elim)
    (fun x hx c _ => by
      simp only [frozenL, List.mem_singleton] at hx; subst hx
      refine ⟨by simp [InFlight.src], fun ht o ho hl => ?_⟩
      simp only [InFlight.target] at ht; subst ht
      obtain ⟨-, rfl⟩ := frozenView_heap ho
      rw [frozen_untracked] at hl; cases hl)

/-- The drop at the frozen count writes nothing. -/
theorem frozen_drop (rd : ByteReader) : DecRef 0x40 frozenView rd (.ok (frozenView, rd)) :=
  ⟨frozenObj, rfl, by
    have : decRef frozenObj.1.rc = some frozenObj.1.rc := by decide
    simp [this]⟩

theorem frozen_taskFree : TaskFree frozenView.heap 0x40 := fun c _ o ho hl => by
  obtain ⟨-, rfl⟩ := frozenView_heap ho
  rw [frozen_untracked] at hl; cases hl

/-- Without a skip from the call, the invariant fails after it: the drop
released the call's reference and wrote nothing. -/
theorem frozen_not_inv (ext' : Nat → Nat) (he : ext' 0x40 = N) :
    ¬ GlobalInv frozenView ext' frozenL [] := fun hG => by
  obtain ⟨⟨S, -, hc, -⟩, -⟩ := hG
  have := hc 0x40 frozenObj N rfl (by simp) (by decide)
  have he' : edgesFrom frozenView.heap S 0x40 = 0 := Nat.eq_zero_of_not_pos fun hp => by
    obtain ⟨b, -, o, ho, hm⟩ := edgesFrom_pos hp
    obtain ⟨-, rfl⟩ := frozenView_heap ho
    cases hm
  rw [he', he] at this
  simp [frozenL, ledgerAt, InFlight.target, InFlight.weight] at this; omega

/-- The one skip a drop of the frozen object that leaves it records. -/
theorem frozen_dropSkips {K : List InFlight}
    (h : DropSkips frozenView.heap frozenView.heap 0x40 K) : K = [.skippedDrop 0x40] := by
  rcases h with ⟨o, o', ho, ho', rfl⟩ | ⟨F, hD, -⟩
  · obtain ⟨-, rfl⟩ := frozenView_heap ho
    obtain ⟨-, rfl⟩ := frozenView_heap ho'
    simp [show (rawCount frozenObj.1.rc).isSome = true by decide]
  · have := hD.freed _ (List.mem_of_head? hD.head)
    simp [frozenView, frozenList, LeanHeap.ofList] at this

/-- Every operation from the call's entry to a state with the view
unchanged and no token left records exactly the drop's skip: the tokens
fix the operation as the drop of the capture. -/
theorem frozen_step_skips {rd : ByteReader} {t : CallState} (ht : t.view.heap = frozenView.heap)
    (hh : ∀ q, t.held q = 0) {K : List InFlight}
    (h : CallStepSkips (CallState.entry [0x40, box 1] frozenView rd) t K) :
    K = [.skippedDrop 0x40] := by
  have e1 : (CallState.entry [0x40, box 1] frozenView rd).held 0x40 = 1 :=
    show argRefs [0x40, box 1] 0x40 = 1 by decide
  have hv : (CallState.entry [0x40, box 1] frozenView rd).view = frozenView := rfl
  rcases h with ⟨a, n, o, -, -, hq, -⟩ | ⟨a, -, -, hq, hs⟩ | ⟨-, -, hq⟩ | ⟨-, p, o, hp, hset, -⟩ |
    ⟨-, a, o, o', ho, h1, -⟩ | ⟨-, a, o, ho, h1, -⟩
  · have := hq 0x40; rw [hh, e1] at this; omega
  · have := hq 0x40; rw [hh, e1] at this
    by_cases ha : (0x40 : Nat) = a
    · subst ha; rw [hv, ht] at hs; exact frozen_dropSkips hs
    · simp [ha] at this
  · have := congrFun hq 0x40; rw [hh, e1] at this; cases this
  · rw [hv] at hp hset; rw [ht] at hset
    have h2 := congrFun hset p
    simp only [LeanHeap.set, ite_true] at h2
    rw [h2] at hp; cases hp
  · rw [hv] at ho; obtain ⟨-, rfl⟩ := frozenView_heap ho; exact absurd h1 (by decide)
  · rw [hv] at ho; obtain ⟨-, rfl⟩ := frozenView_heap ho; exact absurd h1 (by decide)

/-- The call's run records exactly the drop's skip at the frozen count:
every `TraceSkips` of it is `[.skippedDrop 0x40]`. The invariant needs
it, and neither it nor the earlier skip names an object a later drop
frees. -/
example (E : RuntimeEnv A) (P : CallPolicy) (rd : ByteReader) :
    ∃ obs K, CallPost E (fun _ => False) P [0x40, box 1] frozenView rd obs (.ok (box 1, frozenView, rd)) ∧
      TraceSkips (CallState.entry [0x40, box 1] frozenView rd) obs.states K ∧
      (∀ K', TraceSkips (CallState.entry [0x40, box 1] frozenView rd) obs.states K' →
        K' = [.skippedDrop 0x40]) ∧
      GlobalInv frozenView (fun q => frozenExt q + resultRefs (box 1) q) (frozenL ++ K) [] ∧
      ∀ x ∈ frozenL ++ K, ∀ a F H', Deletion frozenView.heap a F H' → x.target ∉ F := by
  obtain ⟨t, hp⟩ := dropCapture_callPost E (fun _ => False) P (c := 0x40) (x := box 1) (by decide)
    (by unfold box addrSpace; decide) frozen_taskFree (frozen_drop rd)
  obtain ⟨K, hk, hK, hG⟩ := hp.globalInv (frozen_entry rd)
  have hp' := hp
  obtain ⟨-, -, s, hrun, hsv, -, hsh, -⟩ := hp'
  have hts : t = s := by
    cases hrun with
    | step _ hrest => cases hrest; rfl
  subst hts
  have hall : ∀ K', TraceSkips (CallState.entry [0x40, box 1] frozenView rd) [t] K' →
      K' = [.skippedDrop 0x40] := fun K' h => by
    cases h with
    | cons hc hrest =>
      cases hrest
      rw [List.append_nil]
      exact frozen_step_skips (by rw [hsv]) (fun q => by
        rw [hsh]; simp [resultRefs, box_isScalar]) hc
  refine ⟨_, K, hp, hk, hall, hG, fun x hx a F H' hD => ?_⟩
  have hL : UntrackedSkips frozenView.heap frozenL := fun x hx => by
    simp only [frozenL, List.mem_singleton] at hx; subst hx
    exact ⟨⟨0x40, .inl rfl⟩, frozenObj, rfl, frozen_untracked, by decide⟩
  exact (hL.append hK).not_freed hD hx

/-! ## A shared closure with a stale edge to a frozen fixed argument -/

/-- A shared closure at 0x100 (count 2, both references held) whose one
fixed argument is the frozen object at 0x200, its edge discounted by a
`stale` entry from the closure: the object's count is the threads' `N`. -/
def fcList : List (Nat × Obj) :=
  [(0x100, (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200])), (0x200, frozenObj)]

def fcView : AllocView := ⟨.ofList fcList, [], [(0x100, 32), (0x200, 8)]⟩

def fcHeld : List (Nat × Nat) := [(0x100, 2), (0x200, N)]

def fcL : List InFlight := [.stale 0x100 0x200]

theorem fc_inv : GlobalInv fcView (heldOf fcHeld) fcL [] :=
  ⟨globalCount_of_check (l := fcList) (by decide), fun _ h => nomatch h⟩

theorem fcView_heap {c : Nat} {o : Obj} (h : fcView.heap c = some o) :
    (c = 0x100 ∧ o = (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200])) ∨
      (c = 0x200 ∧ o = frozenObj) := by
  simp only [fcView, fcList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr ⟨by simpa using he, rfl⟩
    · cases h

/-- The release's increment changes no count: the frozen one skips it. -/
theorem fc_incIter {c : Nat} {o : Obj} (h : fcView.heap c = some o) :
    incIter o.1.rc ([0x200].count c) = o.1.rc := by
  rcases fcView_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem fc_incEach : fcView.heap.incEach [0x200] = fcView.heap := funext fun c => by
  cases h : fcView.heap c with
  | none => simp [LeanHeap.incEach, h]
  | some o => simp [LeanHeap.incEach, h, fc_incIter h]

/-- Whatever the release's run, its increment of the frozen fixed
argument appends exactly one `skippedInc` after the `stale` entry, which
stays, and the invariant holds after it with the drop's skips. -/
theorem fc_release {V' : AllocView} {rd rd' : ByteReader}
    (hr : ReleaseClosure 0x100 fcView rd V' rd') :
    ∃ L₄, DropSkips fcView.heap V'.heap 0x100 L₄ ∧
      GlobalInv V' (fun c => heldOf fcHeld c + [0x200].count c - single 0x100 c)
        (fcL ++ (.skippedInc 0x200 :: L₄)) [] := by
  have ho : fcView.heap 0x100 =
      some (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200]) := rfl
  have hrefs : (ObjBody.closure 0x1000 2 [0x200]).refs = [0x200] := by decide
  obtain ⟨o, ho', L₂, -, h2, hG⟩ := ReleaseClosure.globalInv fc_inv (by decide)
    (fun o ho' h1 => by rw [ho] at ho'; cases ho'; exact absurd h1 (by decide))
    (fun o ho' _ => by
      rw [ho] at ho'; cases ho'
      refine ⟨fun w hw => ?_, fun x _ c hc => ?_⟩
      · rw [hrefs, List.mem_singleton] at hw; subst hw
        exact ⟨List.not_mem_nil, _, rfl, by unfold RcRange; decide⟩
      · obtain ⟨o', ho', h1⟩ := hc.root
        rw [hrefs, fc_incEach, ho] at ho'; cases ho'; cases h1) hr
  rw [ho] at ho'; cases ho'
  obtain ⟨L₃, L₄, hI, hD, rfl⟩ := h2 (by decide)
  rw [hrefs] at hI hD hG
  have hall : ∀ x ∈ L₃, x = .skippedInc 0x200 := fun x hx => by
    obtain ⟨c, rfl⟩ := hI.1 x hx
    by_cases h : c = 0x200
    · rw [h]
    · have hc := hI.2 c
      have h0 : [0x200].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      have hpos := List.count_pos_iff.mpr hx
      rw [h0] at hc
      cases hH : fcView.heap c with
      | none => rw [hH] at hc; simp at hc; omega
      | some o => rw [hH] at hc; simp [incEachSkipped] at hc; omega
  have h1 : L₃.count (.skippedInc 0x200) = 1 := by
    rw [hI.2 0x200]; decide
  have e : L₃ = [.skippedInc 0x200] := by
    rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, List.count_replicate_self] at h1
    rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, h1]; rfl
  subst e
  rw [fc_incEach] at hD
  exact ⟨L₄, hD, by simpa using hG⟩

/-- A run of the release: the increment writes nothing, the drop leaves
the closure alive at 1. -/
theorem fc_release_run (rd : ByteReader) :
    ReleaseClosure 0x100 fcView rd { fcView with heap := fcView.heap.setRc 0x100 1 }
      (writeBytes rd 0x100 (rcBytes 1)) := by
  have ho : fcView.heap 0x100 =
      some (⟨2, 0, 1, Layout.tagClosure⟩, .closure 0x1000 2 [0x200]) := rfl
  refine ⟨⟨2, 0, 1, Layout.tagClosure⟩, 0x1000, 2, [0x200], ho, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  have hrefs : (ObjBody.closure 0x1000 2 [0x200]).refs = [0x200] := by decide
  rw [hrefs]
  refine ⟨fcView, rd, ⟨?_, fun _ _ => rfl, fun c o hc hne => absurd (fc_incIter hc) hne⟩, ?_⟩
  · show fcView = { fcView with heap := fcView.heap.incEach [0x200] }
    rw [fc_incEach]
  · refine ⟨_, ho, ?_⟩
    simp only [decRef_st (show (1 : Int) < 2 by decide)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact ⟨_, ho, rfl, fun x hx => writeBytes_writesOnly _ 0x100 (rcBytes 1) x
      (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- So `fc_release`'s conclusion is reached, with the closure alive. -/
example (rd : ByteReader) : ∃ V' rd', ReleaseClosure 0x100 fcView rd V' rd' ∧
    (V'.heap 0x100).isSome ∧ ∃ L₄, DropSkips fcView.heap V'.heap 0x100 L₄ ∧
      GlobalInv V' (fun c => heldOf fcHeld c + [0x200].count c - single 0x100 c)
        (fcL ++ (.skippedInc 0x200 :: L₄)) [] :=
  ⟨_, _, fc_release_run rd, by simp [LeanHeap.setRc, fcView, fcList, LeanHeap.ofList],
    fc_release (fc_release_run rd)⟩

/-! ## `DecEach` at a frozen count -/

/-- `DecEach` of the call's words, the frozen object's reference and a
tagged scalar, as one step: the drop at the frozen count records a skip,
which the invariant needs. -/
example (rd : ByteReader) :
    ∃ K₂, K₂ = [.skippedDrop 0x40] ∧ UntrackedSkips frozenView.heap ([] ++ K₂) ∧
      GlobalInv frozenView (fun c => heldOf [(0x40, N + 1)] c - argRefs [0x40, box 1] c)
        (frozenL ++ ([] ++ K₂)) [] := by
  have hd : DecEach [0x40, box 1] frozenView rd frozenView rd := by
    simp only [DecEach, show ¬ IsScalar 0x40 by decide, ite_false, box_isScalar, ite_true]
    exact ⟨frozenView, rd, frozen_drop rd, rfl, rfl⟩
  have hG := frozen_inv; rw [frozen_held] at hG
  obtain ⟨K₂, hds, -, h2, h3⟩ := DecEach.globalInv (L := frozenL) (K := []) (by simpa using hG)
    (UntrackedSkips.nil _) (fun c => by rw [← frozen_held]; exact Nat.le_add_left _ _)
    (fun x _ c o _ ho hl => by
      obtain ⟨-, rfl⟩ := frozenView_heap ho
      rw [frozen_untracked] at hl; cases hl) hd
  refine ⟨K₂, ?_, h2, h3⟩
  -- the skips, drop by drop: the capture's, then none for the scalar
  cases hds with
  | scalar hs _ => exact absurd hs (by decide)
  | drop _ hdr hs hrest =>
    obtain ⟨o, ho, hm⟩ := hdr
    have hV : ∀ {V₁ : AllocView} {rd₁ : ByteReader}, DecRef 0x40 frozenView rd (.ok (V₁, rd₁)) →
        V₁ = frozenView := fun hdr' => by
      obtain ⟨o, ho, hm⟩ := hdr'
      cases ho
      have : decRef frozenObj.1.rc = some frozenObj.1.rc := by decide
      simp only [this, ite_true] at hm; exact hm.1
    rw [hV ⟨o, ho, hm⟩] at hs hrest
    rw [frozen_dropSkips hs]
    cases hrest with
    | scalar _ hn => cases hn; rfl
    | drop hs' _ _ _ => exact absurd (box_isScalar 1) hs'

/-! ### Two frozen objects: the skips in the drops' order -/

/-- A drop of an object at the frozen count leaves the view as it is. -/
theorem frozen_decRef_view {V V₁ : AllocView} {rd rd₁ : ByteReader} {a : Nat}
    (ha : V.heap a = some frozenObj) (h : DecRef a V rd (.ok (V₁, rd₁))) : V₁ = V ∧ rd₁ = rd := by
  obtain ⟨o, ho, hm⟩ := h
  rw [ha] at ho; cases ho
  have : decRef frozenObj.1.rc = some frozenObj.1.rc := by decide
  simp only [this, ite_true] at hm; exact hm

/-- Its skip, on any heap. -/
theorem frozen_dropSkips_at {H : LeanHeap} {a : Nat} (ha : H a = some frozenObj) {K : List InFlight}
    (h : DropSkips H H a K) : K = [.skippedDrop a] := by
  rcases h with ⟨o, o', ho, ho', rfl⟩ | ⟨F, hD, -⟩
  · rw [ha] at ho ho'; cases ho; cases ho'
    simp [show (rawCount frozenObj.1.rc).isSome = true by decide]
  · have := hD.freed _ (List.mem_of_head? hD.head); rw [ha] at this; cases this

def twoList : List (Nat × Obj) := [(0x40, frozenObj), (0x80, frozenObj)]

def twoView : AllocView := ⟨.ofList twoList, [], [(0x40, 8), (0x80, 8)]⟩

theorem two_inv : GlobalInv twoView (heldOf [(0x40, N), (0x80, N)]) ([] ++ []) [] :=
  ⟨globalCount_of_check (l := twoList) (by decide), fun _ h => nomatch h⟩

/-- `DecEach` of both: the skips are the first drop's, then the
second's. -/
example (rd : ByteReader) :
    ∃ K₂, K₂ = [.skippedDrop 0x40, .skippedDrop 0x80] ∧ UntrackedSkips twoView.heap ([] ++ K₂) ∧
      GlobalInv twoView (fun c => heldOf [(0x40, N), (0x80, N)] c - argRefs [0x40, 0x80] c)
        ([] ++ ([] ++ K₂)) [] := by
  have h40 : twoView.heap 0x40 = some frozenObj := rfl
  have h80 : twoView.heap 0x80 = some frozenObj := rfl
  have hd : DecEach [0x40, 0x80] twoView rd twoView rd := by
    simp only [DecEach, show ¬ IsScalar 0x40 by decide, show ¬ IsScalar 0x80 by decide, ite_false]
    refine ⟨twoView, rd, ⟨frozenObj, h40, ?_⟩, twoView, rd, ⟨frozenObj, h80, ?_⟩, rfl, rfl⟩ <;>
    · have : decRef frozenObj.1.rc = some frozenObj.1.rc := by decide
      simp [this]
  obtain ⟨K₂, hds, -, h2, h3⟩ := DecEach.globalInv (L := []) (K := []) two_inv
    (UntrackedSkips.nil _) (fun c => by
      by_cases e1 : c = 0x40
      · subst e1; decide
      · by_cases e2 : c = 0x80
        · subst e2; decide
        · have hm : c ∉ [0x40, 0x80] := by simp [e1, e2]
          simp [argRefs, List.count_eq_zero_of_not_mem hm])
    (fun _ h => nomatch h) hd
  refine ⟨K₂, ?_, h2, h3⟩
  cases hds with
  | scalar hs _ => exact absurd hs (by decide)
  | drop _ hdr hs hrest =>
    obtain ⟨rfl, rfl⟩ := frozen_decRef_view h40 hdr
    rw [frozen_dropSkips_at h40 hs]
    cases hrest with
    | scalar hs' _ => exact absurd hs' (by decide)
    | drop _ hdr' hs' hrest' =>
      obtain ⟨rfl, rfl⟩ := frozen_decRef_view h80 hdr'
      rw [frozen_dropSkips_at h80 hs']
      cases hrest'; rfl

/-! ### What `UntrackedSkips` excludes -/

/-- An entry other than a skip, here a pending drop on the frozen object. -/
example : ¬ UntrackedSkips frozenView.heap [.decPending 0x40] := fun h => by
  obtain ⟨⟨c, hc | hc⟩, -⟩ := h _ (List.mem_singleton_self _) <;> cases hc

/-- A skip at a persistent count, which records none. -/
example : ¬ UntrackedSkips (LeanHeap.ofList [(0x40, (⟨0, 8, 0, 0⟩, .ctor [] []))]) [.skippedInc 0x40] :=
  fun h => by
    obtain ⟨-, o, ho, -, hr⟩ := h _ (List.mem_singleton_self _)
    simp only [InFlight.target, LeanHeap.ofList, List.lookup] at ho
    cases ho; revert hr; decide

/-- A skip at a tracked count, which a step leaves at none. -/
example : ¬ UntrackedSkips (LeanHeap.ofList [(0x40, (⟨2, 8, 0, 0⟩, .ctor [] []))]) [.skippedDrop 0x40] :=
  fun h => by
    obtain ⟨-, o, ho, hu, -⟩ := h _ (List.mem_singleton_self _)
    simp only [InFlight.target, LeanHeap.ofList, List.lookup] at ho
    cases ho; revert hu; decide

/-! ## The owned `lean_thunk_get_own` of a value at a frozen count -/

/-- A forced thunk at 0x100 (count 1, held) whose value is the frozen
object at 0x200, held `N - 1` times besides the thunk's edge. -/
def thList : List (Nat × Obj) :=
  [(0x100, (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0])), (0x200, frozenObj)]

def thView : AllocView := ⟨.ofList thList, [], [(0x100, 24), (0x200, 8)]⟩

def thHeld : List (Nat × Nat) := [(0x100, 1), (0x200, N - 1)]

theorem th_inv : GlobalInv thView (heldOf thHeld) ([] ++ []) [] :=
  ⟨globalCount_of_check (l := thList) (by decide), fun _ h => nomatch h⟩

theorem th_incRefN : incRefN frozenObj.1.rc 1 = frozenObj.1.rc := by decide

theorem th_setRc : thView.heap.setRc 0x200 (incRefN frozenObj.1.rc 1) = thView.heap := by
  rw [th_incRefN]
  funext c
  simp only [LeanHeap.setRc]
  split
  · next h => subst h; rfl
  · rfl

/-- A run: the value read, its increment skipped. -/
theorem th_run (S : CodeSpecs) (E : RuntimeEnv A) (rd : ByteReader) :
    ThunkGetOwn S E 0x100 thView rd (.ok (0x200, thView, writeBytes rd 0x200 (rcBytes frozenObj.1.rc))) :=
  ⟨thView, rd, ⟨_, 24, 0x200, 0, rfl, by
      simp only [show (0x200 : Nat) ≠ 0 by decide, ite_false]; exact ⟨_, 24, 0, rfl, by decide, rfl, rfl⟩⟩, by
    simp only [Inc, show ¬ IsScalar 0x200 by decide, ite_false]
    refine ⟨frozenObj, rfl, ?_, ?_, ?_⟩
    · rw [th_setRc]
    · exact fun x hx => writeBytes_writesOnly rd 0x200 _ x (by simpa [rcBytes] using hx)
    · show BytesAt _ _ (rcBytes (incRefN frozenObj.1.rc 1))
      rw [th_incRefN]; exact writeBytes_bytesAt _ _ _⟩

/-- `ThunkGetOwn` as one step: the increment's skip is recorded, at the
untracked count, and the invariant needs it. -/
example (S : CodeSpecs) (E : RuntimeEnv A) (rd : ByteReader) :
    ∃ K₂, K₂ = [.skippedInc 0x200] ∧ UntrackedSkips thView.heap ([] ++ K₂) ∧
      GlobalInv thView (fun c => heldOf thHeld c + resultRefs 0x200 c) ([] ++ ([] ++ K₂)) [] := by
  obtain ⟨K₂, h1, h2, h3⟩ := ThunkGetOwn.globalInv_forced th_inv (UntrackedSkips.nil _)
    ⟨_, 24, 0x200, 0, rfl, by decide⟩
    (fun hdr size v c ht _ => by
      have e : thView.heap 0x100 = some (⟨1, 24, 0, Layout.tagThunk⟩, .sealed .thunk 24 [0x200, 0]) := rfl
      rw [e] at ht; cases ht
      refine ⟨List.not_mem_nil, fun o ho => ?_⟩
      have e' : thView.heap 0x200 = some frozenObj := rfl
      rw [e'] at ho; cases ho; unfold RcRange; decide)
    (th_run S E rd)
  refine ⟨K₂, by rw [h1]; decide, h2, h3⟩

/-- Without the increment's skip the invariant fails: the value's count
did not move. -/
example : ¬ GlobalInv thView (fun c => heldOf thHeld c + resultRefs 0x200 c) [] [] := fun h3 => by
  obtain ⟨⟨S', hS, hc, -⟩, -⟩ := h3
  have := hc 0x200 frozenObj N rfl (by simp) (by decide)
  have hpos : 0 < edgesFrom thView.heap S' 0x200 :=
    edgesFrom_pos_of_mem (hS.2 0x100 rfl) rfl (by decide)
  have hh : heldOf thHeld 0x200 + resultRefs 0x200 0x200 = N := by decide
  simp only [hh, ledgerAt_nil] at this
  omega

end LeanObjectModelTests.CallGlobal
