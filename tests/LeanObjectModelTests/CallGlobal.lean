/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules
import LeanObjectModelTests.ClosureGlobal
import LeanObjectModelTests.Force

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
  closure alive;
- a pending transfer (`decPending`) on an object the call holds whose
  count no drop of the call can exhaust: every step's condition admits
  it (`RunLedgerOK`), and so does the premise `CallReads` with the
  object among those kept referenced, but not with none;
- `DecEach` of a word twice, whose first drop changes the count at which
  the second drop's condition is evaluated: a pending transfer admitted
  at both counts, and a pending acquisition admitted at entry but
  rejected at the count the first drop leaves;
- a retain of an object at count 1 with a ledger entry from it, which
  every step's condition admits, and a retag of it or a write of a byte
  of it past its count, which the write and free clause rejects;
- a drop of a frozen object, which leaves the view as a retain of it
  would but takes a token: the retain's condition is not asked of it;
- a run of two drops of frozen objects: every `TraceSkips` of it is the
  two drops' skips, in their order;
- the global forms of application and forcing (`ApplyGlobal.lean`), their
  premises discharged together on actual returns: the identity closure
  applied, the lazy thunk of the forcing tests forced, and a thunk whose
  value is a heap object forced (the value's reference the thunk's, one
  more for the caller failing there) and read owned (the caller's
  reference added).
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

/-- The entry state of the call. -/
theorem frozen_entry (rd : ByteReader) :
    CallGlobal frozenExt frozenL [] (CallState.entry [0x40, box 1] frozenView rd) [] :=
  CallGlobal.entry (by simpa using frozen_inv) (UntrackedSkips.nil _)
    (fun c o ho => by obtain ⟨rfl, rfl⟩ := frozenView_heap ho; exact ⟨by unfold RcRange; decide, by decide⟩)

/-- No drop can exhaust the frozen object: its logical count is not
tracked. -/
theorem frozen_not_exhausts (a c : Nat) : ¬ DropExhausts frozenView.heap a c := fun hE => by
  cases hE with
  | mk _ ho hl _ _ _ =>
    obtain ⟨-, rfl⟩ := frozenView_heap ho
    rw [frozen_untracked] at hl; cases hl

/-- Every operation's ledger condition holds at the call's entry: the
ledger's skip is about an object the call reads, but at an untracked
count, which no drop can exhaust and which is not at count 1. -/
theorem frozen_stepOK (G : Nat → Prop) (rd : ByteReader) (t : CallState) :
    StepLedgerOK G frozenL [] (CallState.entry [0x40, box 1] frozenView rd) t :=
  ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ x _ c hE => absurd hE (frozen_not_exhausts _ _),
    fun _ o _ ho h1 _ => by
      obtain ⟨-, rfl⟩ := frozenView_heap (o := o) ho; exact absurd h1 (by decide)⟩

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
  obtain ⟨K, hk, hK, hG⟩ := CallPost.globalInv (frozen_entry rd)
    (show RunLedgerOK (fun _ => False) frozenL [] _ [t] from ⟨frozen_stepOK _ rd _, trivial⟩) hp
  simp only [List.nil_append] at hK hG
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
    (fun ws₁ w ws₂ V₁ rd₁ hs hw hd₁ => by
      rcases ws₁ with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp only [DecEach] at hd₁
        obtain ⟨rfl, -⟩ := hd₁; exact fun _ _ c hE => absurd hE (frozen_not_exhausts _ _)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
        obtain ⟨-, rfl, -⟩ := hs; exact absurd (box_isScalar 1) hw
      · simp at hs) hd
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

/-- The same from one premise before the first drop
(`DecEach.globalInv_reads`): the ledger's skip is about an object the
words reach, at an untracked count. -/
example (rd : ByteReader) :
    ∃ K₂, UntrackedSkips frozenView.heap ([] ++ K₂) ∧
      GlobalInv frozenView (fun c => heldOf [(0x40, N + 1)] c - argRefs [0x40, box 1] c)
        (frozenL ++ ([] ++ K₂)) [] := by
  have hd : DecEach [0x40, box 1] frozenView rd frozenView rd := by
    simp only [DecEach, show ¬ IsScalar 0x40 by decide, ite_false, box_isScalar, ite_true]
    exact ⟨frozenView, rd, frozen_drop rd, rfl, rfl⟩
  have hG := frozen_inv; rw [frozen_held] at hG
  obtain ⟨K₂, -, -, h2, h3, -⟩ := DecEach.globalInv_reads (L := frozenL) (K := []) (B := fun _ => 0)
    (by simpa using hG) (UntrackedSkips.nil _)
    (fun c => by rw [← frozen_held]; show 0 + _ ≤ _ + _; omega)
    (fun r b h => by simp [frozenL] at h)
    (fun x _ c o _ ho hl => by
      obtain ⟨-, rfl⟩ := frozenView_heap ho
      rw [frozen_untracked] at hl; cases hl) hd
  exact ⟨K₂, h2, h3⟩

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
    (fun _ _ _ _ _ _ _ _ _ h => nomatch h) hd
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

/-! ## A pending transfer on an object the call reads -/

/-- Another thread's drop of the string at 0x40 (count 2) is pending:
the call holds one reference, the transfer is the other. -/
def pvL : List InFlight := [.decPending 0x40]

def pvExt : Nat → Nat := fun _ => 0

theorem pv_held : (fun q => pvExt q + argRefs [0x40, box 1] q) = heldOf [(0x40, 1)] :=
  funext fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · have hb : (q == 0x40) = false := by simpa using h
      by_cases hs : IsScalar q
      · simp [pvExt, heldOf, argRefs, List.lookup, hb, hs]
      · have hq : q ≠ box 1 := fun e => hs (e ▸ box_isScalar 1)
        have hm : q ∉ [0x40, box 1] := by simp [h, hq]
        simp [pvExt, heldOf, argRefs, List.lookup, hb, hs, List.count_eq_zero_of_not_mem hm]

theorem pv_inv :
    GlobalInv (strView 2) (fun q => pvExt q + argRefs [0x40, box 1] q) (pvL ++ []) [] := by
  rw [pv_held, List.append_nil]
  exact ⟨globalCount_of_check (l := [(0x40, strObj 2)]) (by decide), fun _ h => nomatch h⟩

theorem pv_entry (rd : ByteReader) :
    CallGlobal pvExt pvL [] (CallState.entry [0x40, box 1] (strView 2) rd) [] :=
  CallGlobal.entry pv_inv (UntrackedSkips.nil _) fun c o ho => by
    obtain ⟨rfl, rfl⟩ := strView_heap 2 c o ho; exact ⟨by unfold RcRange; decide, by decide⟩

/-- At counts 2 and 3 no drop exhausts the string: it has no edges to
it, and its count is above the one reference a drop ends. -/
theorem str_not_exhausts {rc : Int} (hrc : rc = 2 ∨ rc = 3) (a c : Nat) :
    ¬ DropExhausts (strView rc).heap a c := fun hE => by
  cases hE with
  | @mk _ o n R ho hn _ _ hle =>
    obtain ⟨rfl, rfl⟩ := strView_heap rc _ _ ho
    have hn2 : 2 ≤ n := by
      rcases hrc with rfl | rfl
      · have : (rcKind (strObj 2).1.rc).logical = some 2 := by decide
        rw [this] at hn; cases hn; decide
      · have : (rcKind (strObj 3).1.rc).logical = some 3 := by decide
        rw [this] at hn; cases hn; decide
    have he : edgesFrom (strView rc).heap R 0x40 = 0 := Nat.eq_zero_of_not_pos fun hp => by
      obtain ⟨b, -, o, ho, hm⟩ := edgesFrom_pos hp
      obtain ⟨-, rfl⟩ := strView_heap rc _ _ ho
      have e : (strObj rc).2.refs = [] := rfl
      rw [e] at hm; cases hm
    rw [he] at hle; split at hle <;> omega

/-- Every operation's ledger condition holds at the call's entry: the
pending transfer is about an object no drop exhausts, and which is not
at count 1. -/
theorem pv_stepOK (G : Nat → Prop) (rd : ByteReader) (t : CallState) :
    StepLedgerOK G pvL [] (CallState.entry [0x40, box 1] (strView 2) rd) t :=
  ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ c hE => absurd hE (str_not_exhausts (.inl rfl) _ _),
    fun _ o _ ho h1 _ => by
      obtain ⟨-, rfl⟩ := strView_heap 2 _ o ho; exact absurd h1 (by decide)⟩

/-- **The run theorem admits a pending transfer on an object the call
reads that no drop of the call can exhaust**: the call drops its
reference to the string (count 2 to 1) while another thread's drop of
the other is pending; each step meets its operation's condition
(`StepLedgerOK`), and the invariant holds at the return, the transfer
still in the ledger. -/
example (E : RuntimeEnv A) (P : CallPolicy) (rd : ByteReader) :
    ∃ obs V' rd' K, CallPost E (fun _ => False) P [0x40, box 1] (strView 2) rd obs
        (.ok (box 1, V', rd')) ∧
      GlobalInv V' (fun q => pvExt q + resultRefs (box 1) q) (pvL ++ ([] ++ K)) [] := by
  obtain ⟨t, hp⟩ := dropCapture_callPost E (fun _ => False) P (c := 0x40) (x := box 1) (by decide)
    (by unfold box addrSpace; decide) (strView_taskFree 2 0x40) (drop_shared rd)
  obtain ⟨K, -, -, hG⟩ := CallPost.globalInv (pv_entry rd)
    (show RunLedgerOK (fun _ => False) pvL [] _ [t] from ⟨pv_stepOK _ rd _, trivial⟩) hp
  exact ⟨_, _, _, K, hp, hG⟩

/-- The pending drop's credit keeps the string (`Kept.root`): the
references outside the call are none, but the ledger's `decPending`
balances to one. -/
theorem pv_kept : Kept pvExt pvL [] (strView 2).heap 0x40 :=
  .root (by simp) (by decide)

/-- A premise asking every entry about an object the call reads at a
tracked count to be a `stale` edge, the one `CallGlobal.entry` asked
before each operation asked its own, rejects it. -/
example : ¬ ∀ x ∈ pvL, x.src.isSome := fun h => by
  simpa [pvL, InFlight.src] using h _ (List.mem_singleton_self _)

/-- A premise asking the references outside the call alone to keep the
string referenced (`P ≤ ext` for the objects it reads, no balance)
rejects it too: there are none. -/
example : ¬ 1 ≤ pvExt 0x40 := by decide

/-- `CallReads` admits it, the string kept by the pending drop's credit
(`pv_kept`), and then gives each operation's condition
(`CallPost.globalInv_reads`). -/
example (E : RuntimeEnv A) (P : CallPolicy) (rd : ByteReader) :
    ∃ obs V' rd' K, CallPost E (fun _ => False) P [0x40, box 1] (strView 2) rd obs
        (.ok (box 1, V', rd')) ∧
      GlobalInv V' (fun q => pvExt q + resultRefs (box 1) q) (pvL ++ ([] ++ K)) [] := by
  obtain ⟨t, hp⟩ := dropCapture_callPost E (fun _ => False) P (c := 0x40) (x := box 1) (by decide)
    (by unfold box addrSpace; decide) (strView_taskFree 2 0x40) (drop_shared rd)
  have hR : CallReads (fun _ => False) pvExt pvL [] (CallState.entry [0x40, box 1] (strView 2) rd) :=
    ⟨fun x hx c _ => by
        simp only [pvL, List.mem_singleton] at hx; subst hx
        exact ⟨by simp [InFlight.src], fun b h => by cases h⟩,
      fun r b h => by simp [pvL] at h,
      fun x hx c _ ht o ho _ => by
        simp only [pvL, List.mem_singleton] at hx; subst hx
        cases ht; exact .inr pv_kept⟩
  obtain ⟨-, K, -, -, hG, -⟩ := CallPost.globalInv_reads (G := fun _ => False)
    (fun _ h => h) (fun _ h => h.elim) (fun _ => Nat.le_refl _) hR (pv_entry rd) hp
  exact ⟨_, _, _, K, hp, hG⟩

/-! ### An unbacked pending increment

The string at count 1; the call holds one reference, another thread the
other, whose increment is pending (`1 = 2 - 1`), with no lender. The
state is synthetic: its counts are the global invariant's, but the
runtime makes no pending acquisition of a single-threaded object (only
the atomic path of a multi-threaded count pauses one), so it shows the
invariant alone does not give `CallReads`. -/

def ipL : List InFlight := [.incPending 0x40]

def ipExt : Nat → Nat := heldOf [(0x40, 1)]

theorem ip_held : (fun q => ipExt q + argRefs [0x40] q) = heldOf [(0x40, 2)] :=
  funext fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · have hb : (q == 0x40) = false := by simpa using h
      have hm : List.count q [0x40] = 0 := List.count_eq_zero.mpr (by simp [h])
      simp [ipExt, heldOf, argRefs, List.lookup, hb, hm]

/-- The state is over the global invariant at the call's entry, -/
theorem ip_entry (rd : ByteReader) :
    CallGlobal ipExt ipL [] (CallState.entry [0x40] (strView 1) rd) [] :=
  CallGlobal.entry (by
      rw [ip_held, List.append_nil]
      exact ⟨globalCount_of_check (l := [(0x40, strObj 1)]) (by decide), fun _ h => nomatch h⟩)
    (UntrackedSkips.nil _) fun c o ho => by
      obtain ⟨rfl, rfl⟩ := strView_heap 1 c o ho; exact ⟨by unfold RcRange; decide, by decide⟩

/-- and the call's drop exhausts the string, under the pending increment; -/
example : DropExhausts (strView 1).heap 0x40 0x40 :=
  .mk (n := 1) [] rfl (by decide) List.nodup_nil (fun _ h => nomatch h) (by simp [edgesFrom])

/-- **so the premise rejects it**: the string's balance is zero (the
reference outside the call and the pending increment cancel), its count
tracked, and no object has an edge to it, so nothing keeps it (`Kept`). -/
example (rd : ByteReader) :
    ¬ CallReads (fun _ => False) ipExt ipL [] (CallState.entry [0x40] (strView 1) rd) := fun h => by
  have hk := h.target _ (List.mem_singleton_self _) 0x40
    (.root (.inl (show 0 < argRefs [0x40] 0x40 by decide))) rfl (strObj 1) rfl (by decide)
  rcases hk with hs | hk
  · simp [InFlight.src] at hs
  · cases hk with
    | root _ hb => revert hb; decide
    | untracked ho hl => cases ho; revert hl; decide
    | edge _ hoy hlt _ _ =>
      obtain ⟨-, rfl⟩ := strView_heap 1 _ _ hoy
      have e : (strObj 1).2.refs = [] := rfl
      simp [e] at hlt

/-! ## `DecEach` whose first drop changes the heap the second runs on -/

/-- The string at count 3, the call holding two references, a third's
drop pending. -/
def str3Held : Nat → Nat := heldOf [(0x40, 2)]

theorem str3_inv : GlobalInv (strView 3) str3Held (pvL ++ []) [] := by
  rw [List.append_nil]
  exact ⟨globalCount_of_check (l := [(0x40, strObj 3)]) (by decide), fun _ h => nomatch h⟩

/-- A drop of the string at count 3 leaves it at 2. -/
theorem str3_dec_heap {V₁ : AllocView} {rd rd₁ : ByteReader}
    (h : DecRef 0x40 (strView 3) rd (.ok (V₁, rd₁))) : V₁.heap = (strView 2).heap := by
  obtain ⟨o, ho, hm⟩ := h
  have ho' : (strView 3).heap 0x40 = some (strObj 3) := rfl
  rw [ho'] at ho; cases ho
  simp only [strObj, decRef_st (show (1 : Int) < 3 by decide)] at hm
  obtain ⟨o, ho, rfl, -⟩ := hm
  rw [ho'] at ho; cases ho
  funext c
  simp only [strView, LeanHeap.setRc, LeanHeap.ofList, List.lookup]
  by_cases e : c = 0x40
  · subst e; rfl
  · have b : (c == 0x40) = false := by simpa using e
    simp [e, b]

/-- The two drops: 3 to 2, then 2 to 1. -/
theorem str3_run (rd : ByteReader) :
    ∃ V₂ rd₂, DecEach [0x40, 0x40] (strView 3) rd V₂ rd₂ ∧ V₂.heap = (strView 1).heap := by
  have d1 : DecRef 0x40 (strView 3) rd (.ok ({ strView 3 with heap := (strView 3).heap.setRc 0x40 2 },
      writeBytes rd 0x40 (rcBytes 2))) :=
    ⟨strObj 3, rfl, by
      simp only [strObj, decRef_st (show (1 : Int) < 3 by decide)]
      exact ⟨strObj 3, rfl, rfl, fun x hx => writeBytes_writesOnly rd 0x40 (rcBytes 2) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩
  have h₁ : ({ strView 3 with heap := (strView 3).heap.setRc 0x40 2 } : AllocView).heap 0x40 =
      some (strObj 2) := rfl
  have d2 : DecRef 0x40 { strView 3 with heap := (strView 3).heap.setRc 0x40 2 }
      (writeBytes rd 0x40 (rcBytes 2))
      (.ok ({ strView 3 with heap := ((strView 3).heap.setRc 0x40 2).setRc 0x40 1 },
        writeBytes (writeBytes rd 0x40 (rcBytes 2)) 0x40 (rcBytes 1))) :=
    ⟨strObj 2, h₁, by
      simp only [strObj, decRef_st (show (1 : Int) < 2 by decide)]
      exact ⟨strObj 2, h₁, rfl, fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes 1) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩
  refine ⟨{ strView 3 with heap := ((strView 3).heap.setRc 0x40 2).setRc 0x40 1 },
    writeBytes (writeBytes rd 0x40 (rcBytes 2)) 0x40 (rcBytes 1), ?_, ?_⟩
  · simp only [DecEach, show ¬ IsScalar 0x40 by decide, ite_false]
    exact ⟨_, _, d1, _, _, d2, rfl, rfl⟩
  · funext c
    simp only [strView, LeanHeap.setRc, LeanHeap.ofList, List.lookup]
    by_cases e : c = 0x40
    · subst e; rfl
    · have b : (c == 0x40) = false := by simpa using e
      simp [e, b]

/-- **`DecEach` under each drop's own condition, on the heap it runs on**
(`DecEach.globalInv`): the second drop's is asked at the count the first
left (2), where no drop exhausts the string either, so the pending
transfer about it, which the words reach, is admitted; the invariant
holds after both, the transfer still in the ledger. -/
example (rd : ByteReader) :
    ∃ V₂ rd₂ K₂, DecEach [0x40, 0x40] (strView 3) rd V₂ rd₂ ∧ V₂.heap = (strView 1).heap ∧
      GlobalInv V₂ (fun c => str3Held c - argRefs [0x40, 0x40] c) (pvL ++ ([] ++ K₂)) [] := by
  obtain ⟨V₂, rd₂, hd, hV₂⟩ := str3_run rd
  obtain ⟨K₂, -, -, -, hG⟩ := DecEach.globalInv (K := []) str3_inv (UntrackedSkips.nil _)
    (fun c => by
      by_cases e : c = 0x40
      · subst e; decide
      · have hm : c ∉ [0x40, 0x40] := by simp [e]
        simp [argRefs, List.count_eq_zero_of_not_mem hm])
    (fun ws₁ w ws₂ V₁ rd₁ hs _ hd₁ => by
      have hV : V₁.heap = (strView 3).heap ∨ V₁.heap = (strView 2).heap := by
        rcases ws₁ with _ | ⟨a, _ | ⟨b, l⟩⟩
        · simp only [DecEach] at hd₁; obtain ⟨rfl, -⟩ := hd₁; exact .inl rfl
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
          obtain ⟨rfl, -, -⟩ := hs
          simp only [DecEach, show ¬ IsScalar 0x40 by decide, ite_false] at hd₁
          obtain ⟨V₀, rd₀, hdr, rfl, -⟩ := hd₁
          exact .inr (str3_dec_heap hdr)
        · simp at hs
      rcases hV with h | h <;> rw [h]
      · exact fun _ _ c hE => absurd hE (str_not_exhausts (.inr rfl) _ _)
      · exact fun _ _ c hE => absurd hE (str_not_exhausts (.inl rfl) _ _))
    hd
  exact ⟨V₂, rd₂, K₂, hd, hV₂, hG⟩

/-! ## A call of two steps: the skips in their order -/

theorem twoView_heap {c : Nat} {o : Obj} (h : twoView.heap c = some o) :
    (c = 0x40 ∨ c = 0x80) ∧ o = frozenObj := by
  simp only [twoView, twoList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨.inl (by simpa using he), rfl⟩
  · split at h
    · next he => cases h; exact ⟨.inr (by simpa using he), rfl⟩
    · cases h

/-- An operation that keeps the heap and ends one token of `a`, one of
the two frozen objects, and no other, records exactly the drop's skip of
`a`. -/
theorem two_step_skips {s t : CallState} {a : Nat} (ha : a = 0x40 ∨ a = 0x80)
    (hs : s.view.heap = twoView.heap) (ht : t.view.heap = twoView.heap)
    (hd : t.held a + 1 = s.held a) {K : List InFlight} (h : CallStepSkips s t K) :
    K = [.skippedDrop a] := by
  have hfa : twoView.heap a = some frozenObj := by rcases ha with rfl | rfl <;> rfl
  rcases h with ⟨a', n, o, -, -, hq, -⟩ | ⟨a', -, -, hq, hsk⟩ | ⟨-, -, hq⟩ | ⟨-, p, o, hp, hset, -⟩ |
    ⟨-, a', o, o', ho, h1, -⟩ | ⟨-, a', o, ho, h1, -⟩
  · have := hq a; split at this <;> omega
  · have := hq a
    by_cases e : a = a'
    · subst e; rw [hs, ht] at hsk; exact frozen_dropSkips_at hfa hsk
    · simp [e] at this; omega
  · rw [hq] at hd; omega
  · rw [hs] at hp hset; rw [ht] at hset
    have h2 := congrFun hset p
    simp only [LeanHeap.set, ite_true] at h2
    rw [h2] at hp; cases hp
  · rw [hs] at ho; obtain ⟨-, rfl⟩ := twoView_heap ho; exact absurd h1 (by decide)
  · rw [hs] at ho; obtain ⟨-, rfl⟩ := twoView_heap ho; exact absurd h1 (by decide)

def twoExt : Nat → Nat := heldOf [(0x40, N - 1), (0x80, N - 1)]

theorem two_held :
    (fun q => twoExt q + argRefs [0x40, 0x80] q) = heldOf [(0x40, N), (0x80, N)] :=
  funext fun q => by
    by_cases h1 : q = 0x40
    · subst h1; decide
    · by_cases h2 : q = 0x80
      · subst h2; decide
      · have b1 : (q == 0x40) = false := by simpa using h1
        have b2 : (q == 0x80) = false := by simpa using h2
        have hm : q ∉ [0x40, 0x80] := by simp [h1, h2]
        simp [twoExt, heldOf, argRefs, List.lookup, b1, b2, List.count_eq_zero_of_not_mem hm]

theorem two_taskFree (a : Nat) : TaskFree twoView.heap a := fun c _ o ho hl => by
  obtain ⟨-, rfl⟩ := twoView_heap ho
  rw [frozen_untracked] at hl; cases hl

theorem two_drop (a : Nat) (ha : twoView.heap a = some frozenObj) (rd : ByteReader) :
    DecRef a twoView rd (.ok (twoView, rd)) :=
  ⟨frozenObj, ha, by
    have : decRef frozenObj.1.rc = some frozenObj.1.rc := by decide
    simp [this]⟩

/-- With an empty ledger every operation's condition holds. -/
theorem stepLedgerOK_nil (G : Nat → Prop) (s t : CallState) : StepLedgerOK G [] [] s t :=
  ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ h => (nomatch h),
    fun _ _ _ _ _ _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩⟩

/-- **A call's run records its skips in the order of its steps**: it
drops the frozen object at 0x40, then the one at 0x80, and returns a
scalar; every `TraceSkips` of the run is the first drop's skip followed
by the second's, and the invariant after the call holds with them in
the ledger. -/
example (E : RuntimeEnv A) (P : CallPolicy) (rd : ByteReader) :
    ∃ obs, CallPost E (fun _ => False) P [0x40, 0x80] twoView rd obs (.ok (box 1, twoView, rd)) ∧
      (∀ K, TraceSkips (CallState.entry [0x40, 0x80] twoView rd) obs.states K →
        K = [.skippedDrop 0x40, .skippedDrop 0x80]) ∧
      ∃ K, TraceSkips (CallState.entry [0x40, 0x80] twoView rd) obs.states K ∧
        GlobalInv twoView (fun q => twoExt q + resultRefs (box 1) q) ([] ++ ([] ++ K)) [] := by
  have h40 : twoView.heap 0x40 = some frozenObj := rfl
  have h80 : twoView.heap 0x80 = some frozenObj := rfl
  let s₀ := CallState.entry [0x40, 0x80] twoView rd
  let s₁ : CallState := ⟨twoView, rd, fun q => s₀.held q - if q = 0x40 then 1 else 0, [], []⟩
  let s₂ : CallState := ⟨twoView, rd, fun q => s₁.held q - if q = 0x80 then 1 else 0, [], []⟩
  have hrun : LegalRun E (fun _ => False) s₀ [s₁, s₂] s₂ :=
    .step (.drop (show 0 < argRefs [0x40, 0x80] 0x40 by decide) (two_taskFree _) (two_drop _ h40 rd))
      (.step (.drop (show 0 < argRefs [0x40, 0x80] 0x80 - (if (0x80 : Nat) = 0x40 then 1 else 0) by
          decide) (two_taskFree _) (two_drop _ h80 rd))
        (.refl _))
  have hheld : s₂.held = resultRefs (box 1) := funext fun q => by
    by_cases h1 : q = 0x40
    · subst h1
      show argRefs [0x40, 0x80] 0x40 - (if (0x40 : Nat) = 0x40 then 1 else 0) -
        (if (0x40 : Nat) = 0x80 then 1 else 0) = resultRefs (box 1) 0x40
      decide
    · by_cases h2 : q = 0x80
      · subst h2
        show argRefs [0x40, 0x80] 0x80 - (if (0x80 : Nat) = 0x40 then 1 else 0) -
          (if (0x80 : Nat) = 0x80 then 1 else 0) = resultRefs (box 1) 0x80
        decide
      · have hm : q ∉ [0x40, 0x80] := by simp [h1, h2]
        simp [s₂, s₁, s₀, CallState.entry, argRefs, resultRefs, box_isScalar, h1, h2,
          List.count_eq_zero_of_not_mem hm]
  have hp : CallPost E (fun _ => False) P [0x40, 0x80] twoView rd ⟨[s₁, s₂], none⟩
      (.ok (box 1, twoView, rd)) :=
    ⟨by unfold box addrSpace; decide, rfl, s₂, hrun, rfl, rfl, hheld, rfl, rfl⟩
  have hall : ∀ K, TraceSkips s₀ [s₁, s₂] K → K = [.skippedDrop 0x40, .skippedDrop 0x80] :=
    fun K h => by
      cases h with
      | cons hc₁ hrest =>
        cases hrest with
        | cons hc₂ hnil =>
          cases hnil
          rw [two_step_skips (.inl rfl) rfl rfl
              (show argRefs [0x40, 0x80] 0x40 - (if (0x40 : Nat) = 0x40 then 1 else 0) + 1 =
                argRefs [0x40, 0x80] 0x40 by decide) hc₁,
            two_step_skips (.inr rfl) rfl rfl
              (show argRefs [0x40, 0x80] 0x80 - (if (0x80 : Nat) = 0x40 then 1 else 0) -
                (if (0x80 : Nat) = 0x80 then 1 else 0) + 1 =
                argRefs [0x40, 0x80] 0x80 - (if (0x80 : Nat) = 0x40 then 1 else 0) by decide) hc₂]
          rfl
  have h₀ : CallGlobal twoExt [] [] s₀ [] :=
    CallGlobal.entry (by rw [two_held]; exact two_inv) (UntrackedSkips.nil _) fun c o ho => by
      obtain ⟨-, rfl⟩ := twoView_heap ho; exact ⟨by unfold RcRange; decide, by decide⟩
  obtain ⟨K, hk, -, hG⟩ := CallPost.globalInv h₀
    (show RunLedgerOK (fun _ => False) [] [] s₀ [s₁, s₂] from
      ⟨stepLedgerOK_nil _ _ _, stepLedgerOK_nil _ _ _, trivial⟩) hp
  exact ⟨_, hp, hall, K, hk, hG⟩

/-! ## Application and forcing over the global invariant -/

/-- With no ledger from before the call, the premise holds at every
state. -/
example {R : Nat → Prop} {B : Nat → Nat} {D : List Nat} {s : CallState} : CallReads R B [] D s :=
  CallReads.nil

/-- The copying code of the closure tests is legal at every entry whose
bytes lay out what it reads: its legality asks nothing of the entry. -/
theorem copySpecs_legalLaid : CodeSpecs.LegalLaid (.anyRoom A) (fun _ => some copySpec) :=
  fun _ _ h _ _ _ _ _ _ _ _ => by cases h; exact legalSpec_legal

/-- And so at every sequential entry (`CodeSpecs.LegalLaid.legal`). -/
example : CodeSpecs.Legal (.anyRoom A) (fun _ => some copySpec) := copySpecs_legalLaid.legal

/-- The identity closure's table, likewise. -/
theorem idSpecs_legalLaid {E : RuntimeEnv A} : CodeSpecs.LegalLaid E idSpecs := by
  intro fn spec h args V rd hw _ _ _ _ obs out hx
  unfold idSpecs at h
  split at h
  · cases h
    match out, hx with
    | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
      subst h0 h1 h2 h3
      exact ⟨(CallPost.returnArg (l := []) (by simp) (hw r (by simp))).sCallPost, Nat.le_refl 0⟩
  · cases h

/-- A consistent view's counts are in range. -/
theorem rcRange_of_wf {V : AllocView} {rd : ByteReader} (hV : V.WF A rd) :
    ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o ho => Obj.rcRange (hV.1.1 c o ho).2.1

/-- **Application over the global invariant**, with the copying code of
the closure tests (legal under the geometric room) and the globals as
the roots: every return of `lean_apply_n` from the invariant with the
closure's and the arguments' references among the threads', the counts
in range, the premise and the layout of what the application reads,
leaves the invariant with the result's reference, the skips at
untracked counts, and the premise and the layout on the result. -/
example {G : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight}
    {D : List Nat} {f r : Nat} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hG : ∀ g, G g → 0 < ext g) (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A G [])
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads G (fun _ => 0) L D (CallState.entry (f :: args) V rd))
    (hap : Apply (fun _ => some copySpec) (.anyRoom A) f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
      CallReads G (fun _ => 0) L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A G [] := by
  obtain ⟨K₂, h1, h2, -, h4, h5⟩ := Apply.globalInv copySpecs_legalLaid
    (RuntimeEnv.packable_of_le _ (by decide)) (fun _ _ h _ hq => by cases h; exact (hq : False).elim) hG (fun _ => Nat.zero_le _) hargs hW h hK
    hrange hR hap
  exact ⟨K₂, h1, h2, h4, h5⟩

/-- **`lean_thunk_get_own` over the global invariant**: the thunk is a
reference the caller keeps, among the roots with the globals. -/
example {G : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight}
    {D : List Nat} {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hG : ∀ g, G g ∨ g = t → 0 < ext g)
    (hW : (CallState.entry [] V rd).ReadsLaid A (fun q => G q ∨ q = t) [])
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads (fun q => G q ∨ q = t) (fun _ => 0) L D (CallState.entry [] V rd))
    (hoff : ThunkKeptOff (fun _ => 0) L D t V)
    (hg : ThunkGetOwn (fun _ => some copySpec) (.anyRoom A) t V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D :=
  by
    obtain ⟨K₂, hK₂, hG₂, -⟩ := ThunkGetOwn.globalInv copySpecs_legalLaid
      (RuntimeEnv.packable_of_le _ (by decide)) (fun _ _ h _ hq => by cases h; exact (hq : False).elim) hG (fun _ => Nat.zero_le _) hW
      (.inr rfl) h hK hrange hR hoff hg
    exact ⟨K₂, hK₂, hG₂⟩


/-! ## A retain of an object at count 1 with an entry from it -/

/-- An object at 0x40, at count 1, whose edge to 0x80 is `stale` (its
ownership elsewhere): the ledger has an entry from 0x40. -/
def rtObj (rc : Int) : Obj := (⟨rc, 16, 0, 0⟩, .ctor [0x80] [])

def rtView : AllocView :=
  ⟨.ofList [(0x40, rtObj 1), (0x80, (⟨1, 8, 0, 0⟩, .ctor [] []))], [], []⟩

def rtL : List InFlight := [.stale 0x40 0x80]

theorem decN_one : ∀ k, decN 1 k = some 1 ∨ decN 1 k = none
  | 0 => .inl rfl
  | k + 1 => by
    rcases decN_one k with h | h
    · right; simp only [decN, h, Option.bind_some]; decide
    · right; simp [decN, h]

/-- **A retain of it meets every operation's condition**: a step that
leaves 0x40 with its body, at count 2, and writes no byte of it past
its count asks nothing of the write and free clause (which a write or free of 0x40, replacing its body, would
fail on the entry from it), and no drop leads to it. -/
example (G : Nat → Prop) (rd : ByteReader) (t : CallState)
    (ht : t.view.heap 0x40 = some (rtObj 2))
    (hbytes : ∀ x, 0x40 + 4 ≤ x → x < 0x40 + (rtObj 1).extent → t.bytes x = rd x) :
    StepLedgerOK G rtL [] (CallState.entry [0x40] rtView rd) t := by
  have h40 : ∀ a, 0 < (CallState.entry [0x40] rtView rd).held a → a = 0x40 := fun a ha => by
    by_cases e : a = 0x40
    · exact e
    · have : List.count a [0x40] = 0 := List.count_eq_zero.mpr (by simp [e])
      simp [CallState.entry, argRefs, this] at ha
  have ho : rtView.heap 0x40 = some (rtObj 1) := rfl
  refine ⟨fun _ _ _ _ _ => by simp, fun a ha hd _ => ?_, fun a o ha ho' _ hb => ?_⟩
  · obtain rfl := h40 a ha
    obtain ⟨o, ho', -, -, k, hk⟩ := DecRef.back hd ht
    have ho' : rtView.heap 0x40 = some o := ho'
    rw [ho] at ho'; cases ho'
    have hk : decN 1 k = some 2 := hk
    rcases decN_one k with h | h <;> rw [h] at hk <;> cases hk
  · obtain rfl := h40 a ha
    have ho' : rtView.heap 0x40 = some o := ho'
    rw [ho] at ho'; cases ho'
    rcases hb with hb | ⟨x, h1, h2, h3⟩
    · rw [ht] at hb; exact absurd rfl hb
    · exact absurd (hbytes x h1 h2) h3

/-- The write and free clause's conclusion fails here: the old form of
the condition, asked on any change at 0x40, rejected the retain. -/
example : ¬ (∀ x ∈ rtL, x.src ≠ some 0x40) := fun h => h _ List.mem_cons_self rfl

/-- **A step that changes a header field other than the count asks the
write and free clause**: a retag of 0x40 (`lean_ctor_set_tag`), its
body and count unchanged, fails on the entry from it. -/
example (G : Nat → Prop) (rd : ByteReader) (t : CallState)
    (ht : t.view.heap 0x40 = some ({ (rtObj 1).1 with tag := 1 }, (rtObj 1).2)) :
    ¬ StepLedgerOK G rtL [] (CallState.entry [0x40] rtView rd) t := fun h =>
  (h.2.2 0x40 (rtObj 1) (show 0 < argRefs [0x40] 0x40 by decide) rfl rfl (.inl (by rw [ht]; decide))).2 _ List.mem_cons_self rfl

/-- **A write of a byte of the object past its count asks the write and
free clause**, though the object as the heap records it is unchanged (a
write to storage its body does not record, as an array's unused
capacity): with a pending acquisition of 0x40, not a `stale` edge, the
condition fails. -/
example (G : Nat → Prop) (rd : ByteReader) (t : CallState)
    (hx : t.bytes (0x40 + 8) ≠ rd (0x40 + 8)) :
    ¬ StepLedgerOK G [.incPending 0x40] [] (CallState.entry [0x40] rtView rd) t := fun h =>
  absurd (h.2.2 0x40 (rtObj 1) (show 0 < argRefs [0x40] 0x40 by decide) rfl rfl
    (.inr ⟨0x40 + 8, by decide, by decide, hx⟩)).1 fun hs => by
      have := hs (.incPending 0x40) List.mem_cons_self rfl
      exact absurd this (by decide)

/-! ## A drop is not a retain -/

/-- **The retain clause asks nothing of a drop**: the drop of the frozen
capture leaves the view as it was, as a retain of it by any count would
(its count frozen), but takes a token where a retain adds them. So the
condition holds even with the capture among the objects being deleted,
which the retain clause, were it asked of every step that leaves the
heap and bytes as a retain does, would reject. -/
example (G : Nat → Prop) (rd : ByteReader) :
    StepLedgerOK G frozenL [0x40] (CallState.entry [0x40, box 1] frozenView rd)
      ⟨frozenView, rd, fun q => argRefs [0x40, box 1] q - if q = 0x40 then 1 else 0, [], []⟩ := by
  refine ⟨fun a n _ _ ht => ?_, (frozen_stepOK G rd _).2⟩
  by_cases ha : a = 0x40
  · subst ha
    have e := congrFun ht 0x40
    simp only [CallState.entry, ite_true] at e
    have : argRefs [0x40, box 1] 0x40 = 1 := by decide
    omega
  · simp [ha]

/-! ## A drop whose condition fails only at the heap it runs on -/

/-- The string at count 2, the call holding two references, a third
outside, its increment pending. -/
def pinL : List InFlight := [.incPending 0x40]

/-- At the call's entry no drop exhausts the string: the drop's condition
holds there. -/
example : DropLedgerOK pinL (strView 2).heap 0x40 :=
  fun _ _ _ hE => absurd hE (str_not_exhausts (.inl rfl) _ _)

/-- **`DecEach` evaluates each drop's condition where the drop runs**:
after the first drop, at count 1, the second can exhaust the string,
and the pending acquisition about it, not a `stale` edge, fails its
condition; `DecEach.globalInv`'s premise does not hold of this run,
though it would on the heap at entry. -/
example (rd : ByteReader) : ¬ ∀ ws₁ w ws₂ V₁ rd₁, [0x40, 0x40] = ws₁ ++ w :: ws₂ →
    ¬ IsScalar w → DecEach ws₁ (strView 2) rd V₁ rd₁ → DropLedgerOK pinL V₁.heap w := by
  intro h
  have d1 : DecRef 0x40 (strView 2) rd (.ok ({ strView 2 with heap := (strView 2).heap.setRc 0x40 1 },
      writeBytes rd 0x40 (rcBytes 1))) :=
    ⟨strObj 2, rfl, by
      simp only [strObj, decRef_st (show (1 : Int) < 2 by decide)]
      exact ⟨strObj 2, rfl, rfl, fun x hx => writeBytes_writesOnly rd 0x40 (rcBytes 1) x
        (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩
  have h₁ : ({ strView 2 with heap := (strView 2).heap.setRc 0x40 1 } : AllocView).heap 0x40 =
      some (strObj 1) := rfl
  have hl := h [0x40] 0x40 [] _ _ rfl (by decide)
    (by simp only [DecEach, show ¬ IsScalar 0x40 by decide, ite_false]
        exact ⟨_, _, d1, rfl, rfl⟩)
  have := (hl _ List.mem_cons_self 0x40 (DropExhausts.of_rc_one h₁ rfl)).1 rfl
  simp [InFlight.src] at this

/-! ## The global forms on actual runs -/

/-- The identity closure's caller passing `lean_box(3)`. -/
theorem id_entry3 : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [0x40, box 3] idView
    (readerOf idList) :=
  entryOK_of idView_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := idList) (by decide)) (by decide))
    (fun a ha hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [idView, idClosure, LeanHeap.Live, LeanHeap.ofList]
      · exact absurd (box_isScalar 3) hs)
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c _ o ho _ => by
      simp only [idView, idClosure, LeanHeap.ofList, List.lookup] at ho
      split at ho
      · next he =>
        cases ho
        have hc : c = 0x40 := by simpa using he
        subst hc
        exact ⟨show (0x40, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])) ∈
          idView.blocks by decide, by unfold Packable; decide⟩
      · cases ho)

theorem id_inv : GlobalInv idView (fun q => 0 + argRefs [0x40, box 3] q) ([] ++ []) [] := by
  have e : heldOf [(0x40, 1)] = fun q => 0 + argRefs [0x40, box 3] q := funext fun q => by
    by_cases h : q = 0x40
    · subst h; decide
    · have hb : (q == 0x40) = false := by simpa using h
      by_cases hs : IsScalar q
      · simp [heldOf, argRefs, List.lookup, hb, hs]
      · have hq : q ≠ box 3 := fun e => hs (e ▸ box_isScalar 3)
        have hm : q ∉ [0x40, box 3] := by simp [h, hq]
        simp [heldOf, argRefs, List.lookup, hb, hs, List.count_eq_zero_of_not_mem hm]
  rw [← e]
  exact ⟨globalCount_of_check (l := idList) (by decide), fun _ h => nomatch h⟩

/-- `lean_apply_1` of the identity closure to `lean_box(3)`: the
closure is freed and its argument returned. -/
theorem id_apply (E : RuntimeEnv A) (rd : ByteReader) :
    Apply1 idSpecs E 0x40 (box 3) idView rd (.ok (box 3, idView.freeObj 0x40, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  refine ⟨idSpec, rfl, idView.freeObj 0x40, rd, ?_, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 24, rfl, by simp [idView], rfl, fun _ _ => rfl⟩

theorem idSpecs_globals : ∀ fn spec, idSpecs fn = some spec → ∀ q, spec.globals q → False :=
  fun fn spec h q hq => by
    unfold idSpecs at h
    split at h
    · cases h; exact hq
    · cases h

/-- **`Apply.globalInv`'s premises hold together, on an actual return**:
the identity closure applied from the invariant, the premise trivial on
the empty ledger; the return leaves the invariant on the freed closure,
with the scalar result's (no) reference. -/
example (E : RuntimeEnv A) : ∃ K₂,
    Apply1 idSpecs E 0x40 (box 3) idView (readerOf idList)
      (.ok (box 3, idView.freeObj 0x40, readerOf idList)) ∧
    GlobalInv (idView.freeObj 0x40) (fun q => 0 + resultRefs (box 3) q) ([] ++ ([] ++ K₂)) [] := by
  have hap := id_apply E (readerOf idList)
  obtain ⟨K₂, -, hG, -⟩ := Apply.globalInv (B := fun _ => 0) idSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide)) idSpecs_globals (fun _ h => h.elim) (fun _ => Nat.zero_le _)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; decide)
    (CallState.ReadsLaid.of_laid (resv := []) id_entry3.wf.laid id_entry3.storage
      (fun _ h => by cases h) fun _ h => by cases h) id_inv
    (UntrackedSkips.nil _) (rcRange_of_wf id_entry3.wf) CallReads.nil hap
  exact ⟨K₂, hap, hG⟩

/-- With no ledger from before the call, clearing a thunk's slot asks
nothing (`ThunkKeptOff`, vacuously). -/
theorem keptOff_nil {t : Nat} {V : AllocView} : ThunkKeptOff (fun _ => 0) [] [] t V :=
  fun _ _ _ _ _ hx => nomatch hx

/-- The lazy thunk's caller: its reference to the thunk outside the
call, and no token. -/
theorem lazy_entry : EntryOK A ⟨lazyExt, []⟩ (fun _ => False) [] lazyView (readerOf lazyList) :=
  entryOK_of lazyView_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := lazyList) (by decide)) (by decide))
    (fun _ h => by simp at h)
    (fun q hq => by
      by_cases e : q = 0x80
      · subst e; simp [lazyView, LeanHeap.Live, LeanHeap.ofList]
      · simp [lazyExt, single, e] at hq)
    (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c hc => (Reachable.of_false (fun q hq => by simp [argRefs] at hq) hc).elim)

/-- Every object at a tracked count is allocator-backed and packable, so
the storage holds over any roots. -/
theorem lazy_storage {R : Nat → Prop} : DropStorage lazyView R := fun c _ o ho _ => by
  rcases lazyView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨show (0x40, Obj.extent (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])) ∈
      lazyView.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩

theorem lazy_inv : GlobalInv lazyView lazyExt ([] ++ []) [] := by
  have e : heldOf [(0x80, 1)] = lazyExt := funext fun q => by
    by_cases h : q = 0x80
    · subst h; decide
    · have hb : (q == 0x80) = false := by simpa using h
      simp [heldOf, lazyExt, single, List.lookup, hb, h]
  rw [← e]
  exact ⟨globalCount_of_check (l := lazyList) (by decide), fun _ h => nomatch h⟩

/-- **`ThunkForce.globalInv`'s premises hold together, on an actual
return**: the lazy thunk, a reference the caller keeps and the read
root, forced from the invariant; the return leaves the invariant with
the references outside the call as they were, the value stored in the
thunk and returned borrowed. -/
example (E : RuntimeEnv A) : ∃ V' rd' K₂,
    ThunkForce idSpecs E 0x80 lazyView (readerOf lazyList) (.ok (box 0, V', rd')) ∧
    GlobalInv V' lazyExt ([] ++ ([] ++ K₂)) [] := by
  obtain ⟨-, rd', hf, -⟩ := lazy_force E (readerOf lazyList)
  obtain ⟨K₂, -, hG, -⟩ := ThunkForce.globalInv (R := (· = 0x80)) (B := fun _ => 0)
    idSpecs_legalLaid (RuntimeEnv.packable_of_le E (by decide))
    (fun fn spec h q hq => (idSpecs_globals fn spec h q hq).elim)
    (fun g hg => by subst hg; decide) (fun _ => Nat.zero_le _)
    (CallState.ReadsLaid.of_laid (resv := []) lazy_entry.wf.laid lazy_storage
      (fun _ h => by cases h) fun _ h => by cases h) rfl lazy_inv
    (UntrackedSkips.nil _) (rcRange_of_wf lazy_entry.wf) CallReads.nil
    keptOff_nil hf
  exact ⟨_, rd', K₂, hf, hG⟩

/-! ## Forcing a thunk whose value is a heap object -/

/-- The const closure's table is legal under every environment: its
code returns its fixed argument. -/
theorem constSpecs_legalLaid {E : RuntimeEnv A} : CodeSpecs.LegalLaid E constSpecs := by
  intro fn spec h args V rd hw _ _ _ _ obs out hx
  unfold constSpecs at h
  split at h
  · cases h
    match out, hx with
    | .ok (r, V', rd'), ⟨h0, h1, h2, h3⟩ =>
      subst h0 h1 h2 h3
      exact ⟨(returnFixed_callPost _ _ _ (box_isScalar 0) (hw r (by simp)) _ _).sCallPost, Nat.le_refl 0⟩
  · cases h

theorem constSpecs_globals : ∀ fn spec, constSpecs fn = some spec → ∀ q, spec.globals q → False :=
  fun fn spec h q hq => by
    unfold constSpecs at h
    split at h
    · cases h; exact hq
    · cases h

/-- An unforced thunk at 0xC0 whose closure, at 0x80, is the const
closure capturing the empty string at 0x40: forcing it returns the
string, a heap object. Everything at count 1, the caller borrowing the
thunk. -/
def ctClosure : Obj := (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x4000 2 [0x40])

def ctList : List (Nat × Obj) :=
  [(0x40, strObj 1), (0x80, ctClosure), (0xC0, (thunkHdr, .sealed .thunk 24 [0, 0x80]))]

def ctView : AllocView := ⟨.ofList ctList, [], [(0x40, 33), (0x80, 32), (0xC0, 24)]⟩

theorem ctView_heap {c : Nat} {o : Obj} (h : ctView.heap c = some o) :
    (c = 0x40 ∧ o = strObj 1) ∨ (c = 0x80 ∧ o = ctClosure) ∨
      (c = 0xC0 ∧ o = (thunkHdr, .sealed .thunk 24 [0, 0x80])) := by
  simp only [ctView, ctList, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

theorem ctView_wf : ctView.WF A (readerOf ctList) := by
  have hok : HeapListOK A ctList := by decide
  refine ⟨encodes_readerOf (by decide) hok, List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [ctView, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
  · refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩
    rcases ctView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | decide

def ctExt : Nat → Nat := single 0xC0

theorem ct_storage {R : Nat → Prop} : DropStorage ctView R := fun c _ o ho _ => by
  rcases ctView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨show (0x40, (strObj 1).extent) ∈ ctView.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨show (0x80, ctClosure.extent) ∈ ctView.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨⟨24, by decide⟩, by unfold Packable; decide⟩

theorem ct_entry : EntryOK A ⟨ctExt, []⟩ (fun _ => False) [] ctView (readerOf ctList) :=
  entryOK_of ctView_wf
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := ctList) (by decide)) (by decide))
    (fun _ h => by simp at h)
    (fun q hq => by
      by_cases e : q = 0xC0
      · subst e; simp [ctView, LeanHeap.Live, LeanHeap.ofList, ctList]
      · simp [ctExt, single, e] at hq)
    (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun c hc => (Reachable.of_false (fun q hq => by simp [argRefs] at hq) hc).elim)

theorem ct_inv : GlobalInv ctView ctExt ([] ++ []) [] := by
  have e : heldOf [(0xC0, 1)] = ctExt := funext fun q => by
    by_cases h : q = 0xC0
    · subst h; decide
    · have hb : (q == 0xC0) = false := by simpa using h
      simp [heldOf, ctExt, single, List.lookup, hb, h]
  rw [← e]
  exact ⟨globalCount_of_check (l := ctList) (by decide), fun _ h => nomatch h⟩

theorem ct_keptOff : ThunkKeptOff (fun _ => 0) [] [] 0xC0 ctView :=
  keptOff_nil

/-- The view once the thunk's closure slot is cleared. -/
abbrev ctCleared : AllocView := ctView.setThunk 0xC0 thunkHdr 24 0 0

theorem ctCleared_80 : ctCleared.heap 0x80 = some ctClosure := by
  simp [AllocView.setThunk, LeanHeap.set, ctView, LeanHeap.ofList, ctList]; rfl

/-- Applying the closure to `lean_box(0)`: at count 1 it is freed, its
fixed argument's reference passing to the code, which returns it. -/
theorem ct_apply (E : RuntimeEnv A) (rd : ByteReader) :
    Apply1 constSpecs E 0x80 (box 0) ctCleared rd (.ok (0x40, ctCleared.freeObj 0x80, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, 2, [0x40], ctCleared_80, ?_⟩
  refine ⟨constSpec, rfl, ctCleared.freeObj 0x80, rd, ?_, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x4000, 2, [0x40], ctCleared_80, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 32, ctCleared_80, by simp [ctView, AllocView.setThunk], rfl, fun _ _ => rfl⟩

/-- The forced view: the closure freed, the string stored in the thunk. -/
abbrev ctForced : AllocView := (ctCleared.freeObj 0x80).setThunk 0xC0 thunkHdr 24 0x40 0

/-- `lean_thunk_get_core` on the thunk has an actual return: the string,
stored in the thunk. -/
theorem ct_force (E : RuntimeEnv A) (rd : ByteReader) :
    ∃ rd', ThunkForce constSpecs E 0xC0 ctView rd (.ok (0x40, ctForced, rd')) := by
  let rd₁ := writeBytes rd (0xC0 + 16) (leBytes 8 0)
  let rd' := writeBytes rd₁ (0xC0 + 8) (leBytes 8 0x40)
  have hw1 : WritesOnly rd rd₁ (0xC0 + 16) 8 := by
    have := writeBytes_writesOnly rd (0xC0 + 16) (leBytes 8 0); simpa using this
  have hw2 : WritesOnly rd₁ rd' (0xC0 + 8) 8 := by
    have := writeBytes_writesOnly rd₁ (0xC0 + 8) (leBytes 8 0x40); simpa using this
  refine ⟨rd', thunkHdr, 24, 0x80, rfl, by decide, rd₁, hw1, writeBytes_bytesAt _ _ _,
    ctCleared.freeObj 0x80, rd₁, thunkHdr, ct_apply E rd₁, ?_, rfl, hw2,
    writeBytes_bytesAt _ _ _⟩
  simp [AllocView.freeObj, LeanHeap.erase, AllocView.setThunk, LeanHeap.set]

theorem ctForced_40 : ctForced.heap 0x40 = some (strObj 1) := by
  simp [AllocView.setThunk, AllocView.freeObj, LeanHeap.erase, LeanHeap.set, ctView,
    LeanHeap.ofList, ctList]

theorem ctForced_C0 : ctForced.heap 0xC0 = some (thunkHdr, .sealed .thunk 24 [0x40, 0]) := by
  simp [AllocView.setThunk, LeanHeap.set]

/-- At the forced view, the string's count of 1 is the thunk's edge, so
no invariant there counts one more reference to it: the result is not
owned by the caller. -/
theorem ctForced_not_owned {K : List InFlight} (hK : UntrackedSkips ctForced.heap K) (ext : Nat → Nat) :
    ¬ GlobalInv ctForced (fun q => ext q + resultRefs 0x40 q) ([] ++ K) [] := fun h => by
  obtain ⟨S, hS, hcount, -⟩ := h.1
  have hc := hcount 0x40 (strObj 1) 1 ctForced_40 List.not_mem_nil (by decide)
  have he := edgesFrom_pos_of_mem (hS.2 0xC0 (by rw [ctForced_C0]; rfl)) ctForced_C0
    (a := 0x40) (by decide)
  rw [List.nil_append, hK.ledgerAt_tracked ctForced_40 (by decide)] at hc
  have hr : resultRefs 0x40 0x40 = 1 := by decide
  simp only [hr] at hc
  omega

/-- **`ThunkForce.globalInv` on a heap value**: forcing the thunk from
the invariant leaves it with the references outside the call as they
were, the string's reference being the thunk's; one more, for the
caller, fails (`ctForced_not_owned`). -/
example (E : RuntimeEnv A) : ∃ rd' K₂,
    ThunkForce constSpecs E 0xC0 ctView (readerOf ctList) (.ok (0x40, ctForced, rd')) ∧
    GlobalInv ctForced ctExt ([] ++ ([] ++ K₂)) [] ∧
    ¬ GlobalInv ctForced (fun q => ctExt q + resultRefs 0x40 q) ([] ++ ([] ++ K₂)) [] := by
  obtain ⟨rd', hf⟩ := ct_force E (readerOf ctList)
  obtain ⟨K₂, hK, hG, -⟩ := ThunkForce.globalInv (R := (· = 0xC0)) (B := fun _ => 0)
    constSpecs_legalLaid (RuntimeEnv.packable_of_le E (by decide))
    (fun fn spec h q hq => (constSpecs_globals fn spec h q hq).elim)
    (fun g hg => by subst hg; decide) (fun _ => Nat.zero_le _)
    (CallState.ReadsLaid.of_laid (resv := []) ct_entry.wf.laid ct_storage
      (fun _ h => by cases h) fun _ h => by cases h) rfl ct_inv
    (UntrackedSkips.nil _) (rcRange_of_wf ct_entry.wf) CallReads.nil ct_keptOff hf
  exact ⟨rd', K₂, hf, hG, ctForced_not_owned hK _⟩

/-- And with resets at untracked counts in the ledger too: none is
about the string, at a tracked count. -/
theorem ctForced_not_owned_resets {R K : List InFlight} (hR : UntrackedResets ctForced.heap R)
    (hK : UntrackedSkips ctForced.heap K) (ext : Nat → Nat) :
    ¬ GlobalInv ctForced (fun q => ext q + resultRefs 0x40 q) ([] ++ (R ++ ([] ++ K))) [] :=
  fun h => by
  obtain ⟨S, hS, hcount, -⟩ := h.1
  have hc := hcount 0x40 (strObj 1) 1 ctForced_40 List.not_mem_nil (by decide)
  have he := edgesFrom_pos_of_mem (hS.2 0xC0 (by rw [ctForced_C0]; rfl)) ctForced_C0
    (a := 0x40) (by decide)
  rw [List.nil_append, List.nil_append, ledgerAt_append, hR.ledgerAt_tracked ctForced_40 (by decide),
    hK.ledgerAt_tracked ctForced_40 (by decide)] at hc
  have hr : resultRefs 0x40 0x40 = 1 := by decide
  simp only [hr] at hc
  omega

/-- **`ThunkForce.globalInv_events` on a heap value**: the general form,
the ledger with the codes' resets (none here); one more reference, for
the caller, fails with them too (`ctForced_not_owned_resets`). -/
example (E : RuntimeEnv A) : ∃ rd' R₂ K₂,
    ThunkForce constSpecs E 0xC0 ctView (readerOf ctList) (.ok (0x40, ctForced, rd')) ∧
    GlobalInv ctForced ctExt ([] ++ (R₂ ++ ([] ++ K₂))) [] ∧
    ¬ GlobalInv ctForced (fun q => ctExt q + resultRefs 0x40 q) ([] ++ (R₂ ++ ([] ++ K₂))) [] := by
  obtain ⟨rd', hf⟩ := ct_force E (readerOf ctList)
  obtain ⟨R₂, K₂, hF, -, hK, hG, -⟩ := ThunkForce.globalInv_events (R := (· = 0xC0)) (B := fun _ => 0)
    constSpecs_legalLaid (RuntimeEnv.packable_of_le E (by decide))
    (fun fn spec h q hq => (constSpecs_globals fn spec h q hq).elim)
    (fun g hg => by subst hg; decide) (fun _ => Nat.zero_le _)
    (CallState.ReadsLaid.of_laid (resv := []) ct_entry.wf.laid ct_storage
      (fun _ h => by cases h) fun _ h => by cases h) rfl ct_inv
    (UntrackedSkips.nil _) (rcRange_of_wf ct_entry.wf) CallReads.nil ct_keptOff hf
  exact ⟨rd', R₂, K₂, hf, hG, ctForced_not_owned_resets hF hK _⟩

/-- The owned view: the string retained for the caller. -/
abbrev ctOwned : AllocView := { ctForced with heap := ctForced.heap.setRc 0x40 2 }

/-- `lean_thunk_get_own` on the thunk has an actual return: the forcing,
then the string's increment, to count 2. -/
theorem ct_getOwn (E : RuntimeEnv A) (rd : ByteReader) :
    ∃ rd', ThunkGetOwn constSpecs E 0xC0 ctView rd (.ok (0x40, ctOwned, rd')) := by
  obtain ⟨rd₁, hf⟩ := ct_force E rd
  refine ⟨writeBytes rd₁ 0x40 (rcBytes 2), ctForced, rd₁,
    ⟨thunkHdr, 24, 0, 0x80, rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact hf⟩, ?_⟩
  simp only [Inc, show ¬ IsScalar 0x40 by decide, ite_false]
  refine ⟨strObj 1, ctForced_40, by rfl, fun x hx => writeBytes_writesOnly rd₁ 0x40 _ x
    (by simpa [rcBytes] using hx), ?_⟩
  show BytesAt _ _ (rcBytes (incRefN 1 1))
  rw [show incRefN 1 1 = 2 by decide]; exact writeBytes_bytesAt _ _ _

/-- **`ThunkGetOwn.globalInv` on a heap value**: the return leaves the
invariant with the caller's reference to the string added, at its count
of 2. -/
example (E : RuntimeEnv A) : ∃ rd' K₂,
    ThunkGetOwn constSpecs E 0xC0 ctView (readerOf ctList) (.ok (0x40, ctOwned, rd')) ∧
    GlobalInv ctOwned (fun q => ctExt q + resultRefs 0x40 q) ([] ++ ([] ++ K₂)) [] := by
  obtain ⟨rd', hg⟩ := ct_getOwn E (readerOf ctList)
  obtain ⟨K₂, -, hG, -⟩ := ThunkGetOwn.globalInv (R := (· = 0xC0)) (B := fun _ => 0)
    constSpecs_legalLaid (RuntimeEnv.packable_of_le E (by decide))
    (fun fn spec h q hq => (constSpecs_globals fn spec h q hq).elim)
    (fun g hg => by subst hg; decide) (fun _ => Nat.zero_le _)
    (CallState.ReadsLaid.of_laid (resv := []) ct_entry.wf.laid ct_storage
      (fun _ h => by cases h) fun _ h => by cases h) rfl ct_inv
    (UntrackedSkips.nil _) (rcRange_of_wf ct_entry.wf) CallReads.nil ct_keptOff hg
  exact ⟨rd', K₂, hg, hG⟩

/-! ## Forcing: what the closure slot alone keeps (`ThunkKeptOff`)

An unforced thunk at 0x80 at a stuck count (`LEAN_RC_STUCK_ST`: unshared,
as `ThunkForcePre` asks, and untracked), its closure at 0x40 at count 1,
the slot's reference its only one, with a pending increment of the
closure and a pending drop of it in the ledger (`1 = 1 - 1 + 1`). The
thunk is a root the caller keeps, holding a reference to it (`tkExt1`,
as forcing asks). Before forcing, the slot's edge from
the untracked thunk keeps the closure (`Kept.edge`), so the premise
holds (`tk_reads`). Forcing clears the slot and hands its reference to
the call (`ThunkForce.cleared`), whose drop of it would free the
closure under the pending increment: nothing keeps it on the cleared
heap, so the premise fails at the application's entry (`tk_not_reads`),
and `ThunkKeptOff`, which the forcing theorems ask, fails. With a
second reference to the closure outside the call (count 2), its root
does not hang from the slot, and `ThunkKeptOff` holds
(`ThunkKeptOff.of_slot`). -/

def tkClo (rc : Int) : Obj := (⟨rc, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

def tkHdr : ObjHdr := ⟨Layout.rcStuckSt, 24, 0, Layout.tagThunk⟩

def tkThunk : Obj := (tkHdr, .sealed .thunk 24 [0, 0x40])

def tkList (rc : Int) : List (Nat × Obj) := [(0x40, tkClo rc), (0x80, tkThunk)]

def tkView (rc : Int) : AllocView := ⟨.ofList (tkList rc), [], [(0x40, 24), (0x80, 24)]⟩

def tkL : List InFlight := [.incPending 0x40, .decPending 0x40]

abbrev tkCleared (rc : Int) : AllocView := (tkView rc).setThunk 0x80 tkHdr 24 0 0

theorem tkThunk_at (rc : Int) : (tkView rc).heap 0x80 = some (tkHdr, .sealed .thunk 24 [0, 0x40]) :=
  rfl

/-- The thunk is unshared, as `ThunkForcePre` asks. -/
example : Unshared tkHdr.rc := by decide

/-- The references outside the call: the caller's to the thunk, which
forcing asks of its root (`ThunkForce.cleared`'s `hG`); and, in the
second fixture, one more to the closure. -/
def tkExt1 : Nat → Nat := heldOf [(0x80, 1)]

def tkExt2 : Nat → Nat := heldOf [(0x40, 1), (0x80, 1)]

/-- The thunk, the read root, is held outside the call in both. -/
example : ∀ g, g = 0x80 → 0 < tkExt1 g := fun g hg => by subst hg; decide

example : ∀ g, g = 0x80 → 0 < tkExt2 g := fun g hg => by subst hg; decide

/-- The counts are the global invariant's: the closure's 1 is the slot's
reference with the ledger's net zero; with one reference outside the
call, 2 (the thunk's stuck count is untracked). -/
example : GlobalInv (tkView 1) tkExt1 (tkL ++ []) [] :=
  ⟨globalCount_of_check (l := tkList 1) (hl := [(0x80, 1)]) (by decide), fun _ h => nomatch h⟩

example : GlobalInv (tkView 2) tkExt2 (tkL ++ []) [] :=
  ⟨globalCount_of_check (l := tkList 2) (hl := [(0x40, 1), (0x80, 1)]) (by decide),
    fun _ h => nomatch h⟩

/-- On the thunk's heap the slot's edge keeps the closure: the thunk is
untracked (`Kept.untracked`) and its edge to the closure owning. -/
theorem tk_kept : Kept tkExt1 tkL [] (tkView 1).heap 0x40 :=
  .edge (.untracked (o := tkThunk) rfl (by decide)) (tkThunk_at 1) (by decide) (by simp) (by decide)

/-- The premise holds before forcing, the thunk among the roots. -/
theorem tk_reads (rd : ByteReader) :
    CallReads (· = 0x80) tkExt1 tkL [] (CallState.entry [] (tkView 1) rd) :=
  ⟨fun x hx _ _ => by
      simp only [tkL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩,
    fun _ _ h => by simp [tkL] at h,
    fun x hx c _ ht o ho _ => by
      simp only [tkL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> (simp only [InFlight.target] at ht; subst ht; exact .inr tk_kept)⟩

/-- On the cleared heap nothing keeps it, on any ledger leaving it no
balance: a tracked count, and no object with an edge to it. -/
theorem tk_not_kept_of {L : List InFlight} (hb : keptBalance tkExt1 L 0x40 < 1) :
    ¬ Kept tkExt1 L [] (tkCleared 1).heap 0x40 := fun h => by
  have hrefs : ∀ y oy, (tkCleared 1).heap y = some oy → oy.2.refs = [] := fun y oy hy => by
    by_cases e : y = 0x80
    · subst e
      have h80 : (tkCleared 1).heap 0x80 = some (tkHdr, .sealed .thunk 24 [0, 0]) := by
        simp [AllocView.setThunk, LeanHeap.set]
      rw [h80] at hy; cases hy; decide
    · simp only [AllocView.setThunk, LeanHeap.set, e, ↓reduceIte, tkView, tkList,
        LeanHeap.ofList, List.lookup] at hy
      split at hy
      · cases hy; decide
      · split at hy
        · next he => exact absurd (by simpa using he) e
        · cases hy
  cases h with
  | root _ hb' => omega
  | untracked ho hl =>
    simp [AllocView.setThunk, LeanHeap.set, tkView, tkList, LeanHeap.ofList] at ho
    subst ho; revert hl; decide
  | edge _ hoy hlt _ _ => rw [hrefs _ _ hoy] at hlt; simp at hlt

theorem tk_not_kept : ¬ Kept tkExt1 tkL [] (tkCleared 1).heap 0x40 :=
  tk_not_kept_of (by decide)

/-- **After clearing the slot the premise fails** at the application's
entry, the closure's reference now the call's: the pending increment is
about the closure, which the call reads at a tracked count and nothing
keeps. -/
theorem tk_not_reads (rd : ByteReader) :
    ¬ CallReads (· = 0x80) tkExt1 tkL [] (CallState.entry [0x40, box 0] (tkCleared 1) rd) :=
  fun h => by
    have hc : (tkCleared 1).heap 0x40 = some (tkClo 1) := by
      simp [AllocView.setThunk, LeanHeap.set, tkView, tkList, LeanHeap.ofList]
    rcases h.target (.incPending 0x40) (by simp [tkL]) 0x40
      (.root (.inl (show 0 < argRefs [0x40, box 0] 0x40 by decide))) rfl (tkClo 1) hc
      (by decide) with hs | hk
    · simp [InFlight.src] at hs
    · exact tk_not_kept hk

/-- **So `ThunkKeptOff` fails**, which the forcing theorems ask. -/
example : ¬ ThunkKeptOff tkExt1 tkL [] 0x80 (tkView 1) := fun h =>
  tk_not_kept (h _ _ _ (tkThunk_at 1) (.incPending 0x40) (by simp [tkL]) rfl (tkClo 1) rfl
    (by decide) tk_kept)

/-- **With a reference outside the call it holds**: the closure is then
kept by its root on both heaps (`ThunkKeptOff.of_slot`). -/
example : ThunkKeptOff tkExt2 tkL [] 0x80 (tkView 2) :=
  ThunkKeptOff.of_slot fun _ _ _ ht _ => by
    rw [tkThunk_at] at ht; cases ht; exact .root (by simp) (by decide)

/-- **An object no entry is about may lose its slot's witness**: with an
empty ledger, the closure kept only by the slot (`Kept.untracked` of
the stuck thunk) is not kept after clearing, but `ThunkKeptOff` asks
nothing of it. -/
example : ThunkKeptOff tkExt1 [] [] 0x80 (tkView 1) :=
  fun _ _ _ _ _ hx => nomatch hx

/-- **Nor is a target only `stale` entries are about**: on a nonempty
ledger whose one entry has a source (synthetic, for the guard alone: a
`stale` edge from 0x100 into the closure), the closure keeps no balance
after clearing (`tk_not_kept_of`), yet `ThunkKeptOff` holds, asking
nothing of entries with a source. -/
example : ¬ Kept tkExt1 [.stale 0x100 0x40] [] (tkCleared 1).heap 0x40 :=
  tk_not_kept_of (by decide)

example : ThunkKeptOff tkExt1 [.stale 0x100 0x40] [] 0x80 (tkView 1) :=
  fun _ _ _ _ x hx hs => by
    simp only [List.mem_singleton] at hx; subst hx; simp [InFlight.src] at hs

/-! ## Application with more edges than counts -/

/-- The identity closure at 0x40, at count 1, applied to the string at
0x200, the call's; and an object at 0x100 that another thread holds,
whose edge to the closure is `stale` (its ownership elsewhere): 0x40 has
two references, its count one. The bytes encode the closure and the
string, not the object at 0x100, which the call does not read; the
allocator backs the closure and the string, `bl` its blocks. -/
def stClosure : Obj := (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x1000 1 [])

def stOther : Obj := (⟨1, 16, 1, 0⟩, .ctor [0x40] [])

def stEnc : List (Nat × Obj) := [(0x40, stClosure), (0x200, strObj 1)]

def stList : List (Nat × Obj) := stEnc ++ [(0x100, stOther)]

def stViewB (bl : List (Nat × Nat)) : AllocView := ⟨.ofList stList, [], bl⟩

def stView : AllocView := stViewB [(0x40, 24), (0x200, 33)]

def stL : List InFlight := [.stale 0x100 0x40]

def stExt : Nat → Nat := single 0x100

theorem stView_heap {bl : List (Nat × Nat)} {c : Nat} {o : Obj} (h : (stViewB bl).heap c = some o) :
    (c = 0x40 ∧ o = stClosure) ∨ (c = 0x200 ∧ o = strObj 1) ∨ (c = 0x100 ∧ o = stOther) := by
  simp only [stViewB, stList, stEnc, List.cons_append, List.nil_append, LeanHeap.ofList,
    List.lookup] at h
  split at h
  · next he => cases h; exact .inl ⟨by simpa using he, rfl⟩
  · split at h
    · next he => cases h; exact .inr (.inl ⟨by simpa using he, rfl⟩)
    · split at h
      · next he => cases h; exact .inr (.inr ⟨by simpa using he, rfl⟩)
      · cases h

/-- The bytes lay out the view off the object at 0x100, with either set
of blocks. -/
theorem stView_laidOff {bl : List (Nat × Nat)}
    (hbl : ∀ b ∈ bl, b = (0x40, 24) ∨ b = (0x200, 33) ∨ b = (0x200, 40))
    (hnd : (bl.map (·.1)).Nodup) : (stViewB bl).LaidOff A (· = 0x100) (readerOf stEnc) := by
  have hE := encodes_readerOf (P := A) (l := stEnc) (by decide) (by decide)
  refine ⟨⟨fun c o h hX => ?_, fun c o h => ?_, fun c d oc od hc hd hne => ?_⟩, List.nodup_nil,
    (fun _ h => nomatch h), hnd, fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  · rcases stView_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hE.1 _ _ rfl
    · exact hE.1 _ _ rfl
    · exact absurd rfl hX
  · rcases stView_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases stView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases stView_heap hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | decide
  · rcases hbl b hb with rfl | rfl | rfl <;>
      refine ⟨⟨_, rfl, by decide⟩, fun c oc hc hne => ?_, (fun _ h => nomatch h), by decide⟩ <;>
      rcases stView_heap hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | exact .inl (by decide) | exact .inr (by decide)

/-- But not off none: the object at 0x100 is not encoded. -/
theorem stView_not_laid {bl : List (Nat × Nat)} : ¬ (stViewB bl).Laid A (readerOf stEnc) := fun h =>
  absurd (h.1.objAt (a := 0x100) (o := stOther) rfl) (by decide)

theorem stView_rcRange : ∀ c o, stView.heap c = some o → RcRange o.1.rc := fun c o h => by
  rcases stView_heap h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold RcRange <;> decide

theorem st_inv : GlobalInv stView (fun q => stExt q + argRefs [0x40, 0x200] q) (stL ++ []) [] := by
  have e : heldOf [(0x40, 1), (0x100, 1), (0x200, 1)] = fun q => stExt q + argRefs [0x40, 0x200] q :=
    funext fun q => by
      by_cases h : q = 0x40
      · subst h; decide
      · by_cases h' : q = 0x100
        · subst h'; decide
        · by_cases h'' : q = 0x200
          · subst h''; decide
          · have hb : (q == 0x40) = false := by simpa using h
            have hb' : (q == 0x100) = false := by simpa using h'
            have hb'' : (q == 0x200) = false := by simpa using h''
            have hm : q ∉ [0x40, 0x200] := by simp [h, h'']
            by_cases hs : IsScalar q
            · simp [heldOf, argRefs, stExt, single, List.lookup, hb, hb', hb'', hs, h']
            · simp [heldOf, argRefs, stExt, single, List.lookup, hb, hb', hb'', hs, h',
                List.count_eq_zero_of_not_mem hm]
  rw [← e, List.append_nil]
  exact ⟨globalCount_of_check (l := stList) (by decide), fun _ h => nomatch h⟩

/-- The closure and the string are allocator-backed, at packable
addresses. -/
theorem st_backed {c : Nat} {o : Obj} (ho : stView.heap c = some o) (hc : c ≠ 0x100) :
    AllocBacked stView c o ∧ Packable c := by
  rcases stView_heap ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨show (0x40, stClosure.extent) ∈ stView.blocks by decide, by unfold Packable; decide⟩
  · exact ⟨show (0x200, (strObj 1).extent) ∈ stView.blocks by decide, by unfold Packable; decide⟩
  · exact absurd rfl hc

/-- The application reads the closure and the string. -/
theorem st_reads {bl : List (Nat × Nat)} {rd : ByteReader} {c : Nat}
    (h : (CallState.entry [0x40, 0x200] (stViewB bl) rd).Reads (fun _ => False) c) :
    c = 0x40 ∨ c = 0x200 := by
  induction h with
  | root hr =>
    rcases hr with hr | hr
    · have hr : 0 < argRefs [0x40, 0x200] _ := hr
      by_cases hs : IsScalar ‹Nat›
      · simp [argRefs, hs] at hr
      · simp only [argRefs, hs, ite_false] at hr
        have hm := List.count_pos_iff.mp hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm
    · exact hr.elim
  | edge _ ho hm ih =>
    rcases ih with rfl | rfl <;> rcases stView_heap ho with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩ <;>
      first | (cases h; done) | simp [stClosure, strObj, ObjBody.refs, ObjBody.fields] at hm

/-- The layout and storage of what the application reads: the bytes lay
out the view off the object at 0x100, which it does not read, and the
closure and the string are allocator-backed. -/
theorem st_readsLaid :
    (CallState.entry [0x40, 0x200] stView (readerOf stEnc)).ReadsLaid A (fun _ => False) [] :=
  ⟨⟨(· = 0x100), stView_laidOff (by decide) (by decide), fun c o hc _ hx => by
    rcases st_reads hc with rfl | rfl <;> exact absurd hx (by decide)⟩,
    fun c hc o ho _ => st_backed ho (by rcases st_reads hc with rfl | rfl <;> decide),
    (fun _ h => by cases h), fun _ h => by cases h⟩

/-- `lean_apply_1` of the identity closure to the string frees the
closure, the `stale` edge into it left dangling, and returns the
string. -/
theorem st_apply (E : RuntimeEnv A) (rd : ByteReader) :
    Apply1 idSpecs E 0x40 0x200 stView rd (.ok (0x200, stView.freeObj 0x40, rd)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  refine ⟨idSpec, rfl, stView.freeObj 0x40, rd, ?_, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨1, 0, 0, Layout.tagClosure⟩, 0x1000, 1, [], rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact ⟨_, 24, rfl, by simp [stView, stViewB], rfl, fun _ _ => rfl⟩

/-- **`Apply.globalInv` without the sequential invariant, on an actual
return**: the closure has a `stale` edge besides the caller's reference,
so no sequential entry holds (`RCSoundMT` counts every physical edge),
and the object at 0x100 is not encoded, so the bytes lay out the view
off it only; but the global invariant, the premise and the layout of
what the call reads hold. The return frees the closure and leaves the
invariant, the premise and the layout on the result, the string, which
is encoded. -/
example (E : RuntimeEnv A) : ∃ K₂,
    Apply1 idSpecs E 0x40 0x200 stView (readerOf stEnc)
      (.ok (0x200, stView.freeObj 0x40, readerOf stEnc)) ∧
    GlobalInv (stView.freeObj 0x40) (fun q => stExt q + resultRefs 0x200 q) (stL ++ ([] ++ K₂)) [] ∧
    CallReads (fun _ => False) (fun _ => 0) stL []
      (CallState.entry [0x200] (stView.freeObj 0x40) (readerOf stEnc)) ∧
    (CallState.entry [0x200] (stView.freeObj 0x40) (readerOf stEnc)).ReadsLaid A (fun _ => False) [] ∧
    ObjAt A (readerOf stEnc) 0x200 (strObj 1) ∧
    ¬ stView.Laid A (readerOf stEnc) ∧
    ∀ (F : CallFrame) (G : Nat → Prop), ¬ EntryOK A F G [0x40, 0x200] stView (readerOf stEnc) := by
  have hap := st_apply E (readerOf stEnc)
  have hR : CallReads (fun _ => False) (fun _ => 0) stL []
      (CallState.entry [0x40, 0x200] stView (readerOf stEnc)) :=
    ⟨fun x hx c hc => by
        simp only [stL, List.mem_singleton] at hx; subst hx
        rcases st_reads hc with rfl | rfl <;> exact ⟨by decide, fun _ h => by cases h⟩,
      fun r b h => by simp [stL] at h,
      fun x hx c _ _ _ _ _ => by
        simp only [stL, List.mem_singleton] at hx; subst hx; exact .inl rfl⟩
  have hW₀ := st_readsLaid
  obtain ⟨K₂, -, hG, -, hR', hW⟩ := Apply.globalInv (B := fun _ => 0) idSpecs_legalLaid
    (RuntimeEnv.packable_of_le E (by decide)) idSpecs_globals (fun _ h => h.elim) (fun _ => Nat.zero_le _)
    (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; decide) hW₀ st_inv
    (UntrackedSkips.nil _) stView_rcRange hR hap
  refine ⟨K₂, hap, hG, hR', hW, hW.objAt (.root (.inl (by decide))) (by decide),
    stView_not_laid, fun F G hI => ?_⟩
  obtain ⟨S, hS, hb⟩ := hI.sound
  have hc := hb 0x40 stClosure 1 rfl rfl
  have he := edgesFrom_pos_of_mem (hS.2 0x100 rfl) (H := stView.heap) (o := stOther)
    rfl (a := 0x40) (by decide)
  have hr : argRefs [0x40, 0x200] 0x40 = 1 := by decide
  simp only [CallState.entry, hr] at hc
  omega

/-- The same heap and bytes with the string's block recorded at 40
bytes, not at its extent of 33, the size `lean_free_object` derives from
its header and passes to `lean_dealloc` (`AllocBacked`). -/
def stUnbacked : AllocView := stViewB [(0x40, 24), (0x200, 40)]

/-- A call on the closure and the string may free the string, its block
recorded at any size: the model's `lean_free_object` (`CallStep.free`,
`FreeObject`) asks only that some block be recorded at its address. -/
theorem st_free (E : RuntimeEnv A) (G : Nat → Prop) {bl : List (Nat × Nat)} {n : Nat}
    (hn : (0x200, n) ∈ bl) (rd : ByteReader) :
    ∃ t, CallStep E G (CallState.entry [0x40, 0x200] (stViewB bl) rd) t ∧
      t.view = (stViewB bl).freeObj 0x200 :=
  ⟨_, .free (a := 0x200) (o := strObj 1) (show 0 < argRefs [0x40, 0x200] 0x200 by decide) rfl rfl
    trivial ⟨strObj 1, n, rfl, hn, rfl, fun _ _ => rfl⟩,
    rfl⟩

/-- **A free of storage the allocator did not hand out as such is
rejected**: the same modelled free of the string (`st_free`), which the
call holds the only reference to, at count 1 with no entry about it, is
admitted from both views. Where the string is allocator-backed
(`stView`) the layout and storage of what the call reads hold, as do
the global invariant and the premise (the application example above).
Where its block is recorded at another size (`stUnbacked`) the bytes
still lay out the view off the object at 0x100 and the global invariant
holds, but the layout and storage of what the call reads do not: the
free would pass `lean_dealloc` a size the block was not allocated
with. -/
example (E : RuntimeEnv A) (G : Nat → Prop) (rd : ByteReader) :
    (∃ t, CallStep E G (CallState.entry [0x40, 0x200] stView rd) t ∧
      t.view = stView.freeObj 0x200) ∧
    (∃ t, CallStep E G (CallState.entry [0x40, 0x200] stUnbacked rd) t ∧
      t.view = stUnbacked.freeObj 0x200) ∧
    (CallState.entry [0x40, 0x200] stView (readerOf stEnc)).ReadsLaid A (fun _ => False) [] ∧
    stUnbacked.LaidOff A (· = 0x100) (readerOf stEnc) ∧
    GlobalInv stUnbacked (fun q => stExt q + argRefs [0x40, 0x200] q) (stL ++ []) [] ∧
    ∀ R resv, ¬ (CallState.entry [0x40, 0x200] stUnbacked (readerOf stEnc)).ReadsLaid A R resv := by
  refine ⟨st_free E G (n := 33) (by decide) rd, st_free E G (n := 40) (by decide) rd, st_readsLaid,
    stView_laidOff (by decide) (by decide), ⟨st_inv.1, fun _ h => nomatch h⟩, fun R resv h => ?_⟩
  have hb : (0x200, (strObj 1).extent) ∈ stUnbacked.blocks :=
    (h.storage 0x200 (.root (.inl (by decide))) (strObj 1) rfl (by decide)).1
  exact absurd hb (by decide)

end LeanObjectModelTests.CallGlobal
