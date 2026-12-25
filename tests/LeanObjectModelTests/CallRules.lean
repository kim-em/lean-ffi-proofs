/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RCChecks

/-!
# The operation rules of a call: non-vacuity

Legal runs for three callees, each from every entry state it applies to,
with ordinary entry states satisfying `EntryOK`, and the summary
(`CallPost.summary`) applied to them:
- an identity callee, which returns its argument and makes no operation;
- a callee that allocates a fresh `String` (the empty one) and returns
  it: an allocation, its initialization and its publication;
- a callee that drops a capture and returns its other argument;
- a getter of an initialized persistent global, whose elided increment
  is projected as a `retain` that leaves the count at 0.

The out-of-memory end needs a legal observed prefix ending at the failed
allocation (`CallPost` at `.abort`): what it excludes is an actual
execution that does not project onto the rules, which only the trusted
premise and the fixtures speak to.
-/

namespace LeanObjectModelTests

open LeanObjectModel

/-- The address profile these tests are stated at: `aarch64_va48`, whose
top (`2 ^ 48`) is the bound the tests were written against. -/
private abbrev A : AddrProfile := .aarch64_va48

/-! ## Finite views -/

/-- `readerOf` encodes a finite heap that passes the checks. -/
theorem encodes_readerOf {P : AddrProfile} {l : List (Nat × Obj)} (hnd : (l.map (·.1)).Nodup)
    (h : HeapListOK P l) : Encodes P (.ofList l) (readerOf l) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact (encodes_ofList_iff hnd _).mpr ⟨fun p hp => .of_encode (h1 p hp).1 (h1 p hp).2.1 (h1 p hp).2.2
    (readerOf_bytesAt hnd (fun q hq => (h1 q hq).2.1) h3 hp), h2, h3⟩

/-- The empty string at count `rc`, as `lean_alloc_object` leaves it
(`m_cs_sz` 0), with capacity 1 (its terminator). -/
def strObj (rc : Int) : Obj := (⟨rc, 0, 0, Layout.tagString⟩, .string 1 0 [])

theorem strObj_extent (rc : Int) : (strObj rc).extent = 33 := rfl

/-- A view holding one empty string at 0x40, allocator-backed. -/
def strView (rc : Int) : AllocView := ⟨.ofList [(0x40, strObj rc)], [], [(0x40, 33)]⟩

theorem strView_heap (rc : Int) (c : Nat) (o : Obj) (h : (strView rc).heap c = some o) :
    c = 0x40 ∧ o = strObj rc := by
  simp only [strView, LeanHeap.ofList, List.lookup] at h
  split at h
  · next he => cases h; exact ⟨by simpa using he, rfl⟩
  · cases h

theorem strView_wf (rc : Int) (hrc : rc = 0 ∨ rc = 1 ∨ rc = 2) :
    (strView rc).WF A (readerOf [(0x40, strObj rc)]) := by
  have hok : HeapListOK A [(0x40, strObj rc)] := by rcases hrc with rfl | rfl | rfl <;> decide
  refine ⟨encodes_readerOf (by simp) hok, List.nodup_nil, (fun _ h => nomatch h), by simp [strView],
    fun b hb => ?_, hok.readerOf_within⟩
  simp only [strView, List.mem_singleton] at hb; subst hb
  refine ⟨⟨strObj rc, by simp [strView, LeanHeap.ofList], by rw [strObj_extent]; exact Nat.le_refl _⟩,
    fun c oc hc hne => absurd (strView_heap rc c oc hc).1 hne, (fun _ h => nomatch h), by decide⟩

/-- Everything in a view of one string is in the domain of a drop. -/
theorem strView_storage (rc : Int) (R : Nat → Prop) : DropStorage (strView rc) R := by
  intro c _ o ho _
  obtain ⟨rfl, rfl⟩ := strView_heap rc c o ho
  refine ⟨?_, by unfold Packable; decide⟩
  show (0x40, (strObj rc).extent) ∈ [(0x40, 33)]
  rw [strObj_extent]; exact List.mem_cons_self

/-- No task anywhere: no drop reaches one. -/
theorem taskFree_of {H : LeanHeap} {a : Nat}
    (h : ∀ c o, H c = some o → ∀ size fs, o.2 ≠ .sealed .task size fs) : TaskFree H a :=
  fun c _ o ho _ => h c o ho

theorem strView_taskFree (rc : Int) (a : Nat) : TaskFree (strView rc).heap a :=
  taskFree_of fun c o ho => by obtain ⟨rfl, rfl⟩ := strView_heap rc c o ho; simp [strObj]

/-! ## An identity callee -/

theorem argRefs_singleton (x : Nat) : argRefs [x] = resultRefs x :=
  argRefs_scalars_append (l := []) (by simp) x

/-- A callee that returns its argument obeys the rules, with no
operation: the argument's reference is the result's. -/
theorem identity_callPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) {x : Nat}
    (hx : x < addrSpace) (V : AllocView) (rd : ByteReader) :
    CallPost E G P [x] V rd ⟨[], none⟩ (.ok (x, V, rd)) :=
  ⟨hx, rfl, _, .refl _, rfl, rfl, argRefs_singleton x, rfl, rfl⟩

/-- An ordinary entry: the identity applied to an exclusive string. -/
theorem entry_id : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [0x40] (strView 1)
    (readerOf [(0x40, strObj 1)]) :=
  entryOK_of (strView_wf 1 (.inr (.inl rfl)))
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := [(0x40, strObj 1)]) (by decide))
      (by decide))
    (fun a ha _ => by simp only [List.mem_singleton] at ha; subst ha; simp [strView, LeanHeap.Live, LeanHeap.ofList])
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h) (strView_storage 1 _)

/-- Its summary: the string comes back, live and in a drop's domain. -/
example (E : RuntimeEnv A) (P : CallPolicy) :
    (strView 1).heap.Live 0x40 ∧
      DropPre (fun q => 0 + resultRefs 0x40 q) (resultRefs 0x40) 0x40 (strView 1) :=
  have h := ((identity_callPost E _ P (x := 0x40) (by decide) _ _).summary entry_id).2.2.1 (by decide)
  ⟨h.1, h.2 (strView_taskFree 1 _)⟩

/-- A nested call: a caller holding the string calls the identity on
it, and reaches the returned state by a legal run of its own
(`CallPost.nest`). -/
example (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (V : AllocView) (rd : ByteReader) :
    ∃ tr, LegalRun E G (CallState.entry [0x40] V rd) tr
      ⟨V, rd, fun q => argRefs [0x40] q - argRefs [0x40] q + resultRefs 0x40 q, [], []⟩ :=
  ⟨_, CallPost.nest (fun _ h => h) (fun _ => Nat.le_refl _)
    (identity_callPost E G P (x := 0x40) (by decide) V rd)⟩

/-! ## A callee that allocates a `String` -/

/-- The observation of a callee that allocates a 33-byte block at `p`,
writes an empty string into it and publishes it: an allocation, a write
inside the raw block, and the publication. -/
def allocStrObs (V : AllocView) (rd : ByteReader) (p : Nat) : CallObs :=
  ⟨[⟨{ V with pending := (p, 33) :: V.pending }, rd, argRefs [box 0], [(p, 33)], []⟩,
    ⟨{ V with pending := (p, 33) :: V.pending }, writeBytes rd p (strObj 1).encode, argRefs [box 0],
      [(p, 33)], []⟩,
    ⟨({ V with pending := (p, 33) :: V.pending } : AllocView).publish p (strObj 1),
      writeBytes rd p (strObj 1).encode,
      fun q => argRefs [box 0] q - (strObj 1).2.refs.count q + if q = p then 1 else 0,
      [(p, 33)].erase (p, (strObj 1).extent), []⟩], none⟩

/-- It asks for one 33-byte block: 40 bytes, rounded to a word. -/
theorem allocStrObs_demand (V : AllocView) (rd : ByteReader) (p : Nat) (s : CallState)
    (hs : s.raw = []) : (allocStrObs V rd p).demand s = 40 := by
  simp [allocStrObs, CallObs.demand, CallObs.requests, CallState.grants, CallState.grant, hs,
    strObj_extent, align8]

/-- A callee that ignores a tagged-scalar argument (a `Unit`, say) and
returns a fresh empty string, from any state with a fresh block at a
packable address `p`: `lean_alloc_object`, the string's bytes written
into its block, and its publication. -/
theorem allocString_callPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (V : AllocView)
    (rd : ByteReader) {p : Nat} (hfresh : V.FreshBlock E 33 p) (hpk : Packable p)
    (hu : p + 33 ≤ A.top) :
    CallPost E G P [box 0] V rd (allocStrObs V rd p) (.ok (p,
      ({ V with pending := (p, 33) :: V.pending } : AllocView).publish p (strObj 1),
      writeBytes rd p (strObj 1).encode)) := by
  obtain ⟨hn, hE, hok, hap⟩ := hfresh
  have hlen : (strObj 1).encode.length ≤ 33 := strObj_extent 1 ▸ Obj.encode_length_le (by decide)
  have hpns : ¬ IsScalar p := fun h => by
    simp only [IsScalar] at h; have := hok.2.1; omega
  have h0 : argRefs [box 0] = fun _ => 0 := by
    funext q; simp only [argRefs]; split
    · rfl
    · next h => exact List.count_eq_zero.mpr fun hm => h ((List.mem_singleton.mp hm) ▸ box_isScalar 0)
  refine ⟨by unfold Packable at hpk; unfold addrSpace; omega, rfl, _,
    .step (.alloc hpk hu (by decide) ⟨hn, hE, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .step (.init (p := p) (n := 33) (q := p) (m := (strObj 1).encode.length) List.mem_cons_self
      (Nat.le_refl _) (by omega) (writeBytes_writesOnly rd p _)) <|
    .step (.publish (p := p) (o := strObj 1) (by rw [strObj_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [strObj_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, .inl rfl⟩ (fun _ _ h => nomatch h) (by simp [strObj]) (by simp [strObj, ObjBody.refs,
          ObjBody.fields])) <| .refl _, rfl, rfl, ?_, ?_⟩
  · funext q
    simp only [h0, resultRefs]
    by_cases hq : q = p
    · subst hq; simp [hpns]
    · simp [hq]
  · simp [strObj_extent]

/-- The fresh string represents `""`. -/
theorem emptyString_repr (V : AllocView) {p : Nat} (hp : IsObjPtr p) :
    LeanRepr.boxed (({ V with pending := (p, 33) :: V.pending } : AllocView).publish p (strObj 1)).heap
      "" p :=
  ⟨hp, ⟨1, 0, 0, Layout.tagString⟩, 1, by simp [AllocView.publish, strObj], rfl⟩

/-- The out-of-memory end of the same callee: its allocation failed. -/
example (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (V : AllocView) (rd : ByteReader) :
    CallPost E G P [box 0] V rd ⟨[], some (.outOfMemory 33)⟩ .abort :=
  ⟨⟨_, .refl _⟩, _, rfl, show 0 < 33 ∧ 33 ≤ oomMax A by decide⟩

/-- An entry with a fresh block: the empty view. -/
theorem entry_empty : EntryOK A ⟨fun _ => 0, []⟩ (fun _ => False) [box 0] (.ofHeap .empty)
    (fun _ => none) :=
  entryOK_of (AllocView.wf_empty fun _ _ h => nomatch h) ⟨[], ⟨List.nodup_nil, fun _ h => by simp [AllocView.ofHeap,
      LeanHeap.empty] at h⟩, fun _ _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h⟩
    (fun a ha hs => by simp only [List.mem_singleton] at ha; exact absurd (ha ▸ box_isScalar 0) hs)
    (fun _ h => by simp at h) (fun _ h => h.elim) (fun _ h => nomatch h)
    (fun _ _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h)

/-- Its summary from the empty view, in an environment where the block
at 0x40 is fresh: the result is live and in the domain of a drop. -/
example (E : RuntimeEnv A) (hE : E.Fresh 0x40 33) (P : CallPolicy) :
    ∃ V' rd', V'.WF A rd' ∧ V'.heap.Live 0x40 ∧
      DropPre (fun q => 0 + resultRefs 0x40 q) (resultRefs 0x40) 0x40 V' := by
  have h := allocString_callPost E (fun _ => False) P (.ofHeap .empty) (fun _ => none) (p := 0x40)
    ⟨by decide, hE, by decide, fun _ _ h => by simp [AllocView.ofHeap, LeanHeap.empty] at h,
      by simp [AllocView.ofHeap], by simp [AllocView.ofHeap]⟩ (by unfold Packable; decide) (by decide)
  obtain ⟨hwf, -, hr, -⟩ := h.summary entry_empty
  refine ⟨_, _, hwf, (hr (by decide)).1, (hr (by decide)).2 (taskFree_of fun c o ho => ?_)⟩
  simp only [AllocView.publish] at ho
  split at ho
  · cases ho; simp [strObj]
  · simp [AllocView.ofHeap, LeanHeap.empty] at ho

/-- The caller of a nested call to the allocating callee: a reference
to `0x200` and a raw block at `0x1000` of its own, and no reference to
the tagged-scalar argument. -/
def callerR (V : AllocView) (rd : ByteReader) : CallState := ⟨V, rd, single 0x200, [(0x1000, 16)], []⟩

/-- **A callee's states seen from its caller** (`CallState.lift`,
`CallPost.nest`): the allocating callee called from `callerR` is a legal
run of the caller's through the lifted states, each of which has the
caller's reference to `0x200` and its raw block alongside the callee's
own; the run ends
with the caller's reference, the result's and the caller's block. This
tests the lift's bookkeeping only: `V` need not hold an object at `0x200`
or a pending block at `0x1000`, so `callerR` need not be a caller meeting
`CallInv`. -/
theorem allocString_nest (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) (V : AllocView)
    (rd : ByteReader) {p : Nat} (hfresh : V.FreshBlock E 33 p) (hpk : Packable p)
    (hu : p + 33 ≤ A.top) :
    LegalRun E G (callerR V rd)
        ((allocStrObs V rd p).states.map
          (CallState.lift (fun q => single 0x200 q - argRefs [box 0] q) [(0x1000, 16)] []))
        ⟨({ V with pending := (p, 33) :: V.pending } : AllocView).publish p (strObj 1),
          writeBytes rd p (strObj 1).encode,
          fun q => single 0x200 q - argRefs [box 0] q + resultRefs p q, [(0x1000, 16)], []⟩ ∧
      ∀ t ∈ (allocStrObs V rd p).states.map
          (CallState.lift (fun q => single 0x200 q - argRefs [box 0] q) [(0x1000, 16)] []),
        1 ≤ t.held 0x200 ∧ (0x1000, 16) ∈ t.raw := by
  refine ⟨CallPost.nest (fun _ h => h) (fun q => ?_) (allocString_callPost E G P V rd hfresh hpk hu), ?_⟩
  · have : argRefs [box 0] q = 0 := by
      simp only [argRefs]; split
      · rfl
      · next h => exact List.count_eq_zero.mpr fun hm => h ((List.mem_singleton.mp hm) ▸ box_isScalar 0)
    show argRefs [box 0] q ≤ single 0x200 q
    omega
  · intro t ht
    simp only [allocStrObs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    have h0 : argRefs [box 0] 0x200 = 0 := by decide
    rcases ht with rfl | rfl | rfl <;>
      simp [CallState.lift, single, h0, AllocView.publish, List.erase_cons_head, strObj_extent]

/-! ## A callee that drops a capture -/

/-- A callee that drops its first argument (a capture) and returns its
second: one drop. -/
theorem dropCapture_callPost (E : RuntimeEnv A) (G : Nat → Prop) (P : CallPolicy) {c x : Nat}
    {V V₁ : AllocView} {rd rd₁ : ByteReader} (hc : ¬ IsScalar c)
    (hx : x < addrSpace) (hT : TaskFree V.heap c) (h : DecRef c V rd (.ok (V₁, rd₁))) :
    ∃ s, CallPost E G P [c, x] V rd ⟨[s], none⟩ (.ok (x, V₁, rd₁)) := by
  have hpos : 0 < (CallState.entry [c, x] V rd).held c := by
    simp [CallState.entry, argRefs, hc]
  refine ⟨_, hx, rfl, _, .step (.drop hpos hT h) (.refl _), rfl, rfl, ?_, rfl, rfl⟩
  funext q
  simp only [CallState.entry, argRefs, resultRefs]
  by_cases hqc : q = c
  · subst hqc
    by_cases hxq : x = q
    · subst hxq; simp [hc]
    · simp [hc, Ne.symm hxq, hxq]
  · by_cases hqx : q = x
    · subst hqx
      by_cases hs : IsScalar q
      · simp [hs]
      · simp [hs, hqc, Ne.symm hqc]
    · by_cases hs : IsScalar q
      · simp [hs, hqx]
      · simp [hs, hqx, hqc, Ne.symm hqc, Ne.symm hqx]

/-- A shared capture: the string at 0x40 at count 2, one reference the
caller's and one the call's. Its drop decrements the count. -/
theorem drop_shared (rd : ByteReader) :
    DecRef 0x40 (strView 2) rd (.ok ({ strView 2 with heap := (strView 2).heap.setRc 0x40 1 },
      writeBytes rd 0x40 (rcBytes 1))) :=
  ⟨strObj 2, rfl, by
    simp only [strObj, decRef_st (show (1 : Int) < 2 by decide)]
    exact ⟨strObj 2, rfl, rfl, fun x hx => writeBytes_writesOnly rd 0x40 (rcBytes 1) x
      (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩⟩

/-- The entry of that call: the caller keeps one reference to the
string, and the call gets the other with a tagged-scalar argument. -/
theorem entry_drop : EntryOK A ⟨fun q => if q = 0x40 then 1 else 0, []⟩ (fun _ => False) [0x40, box 1]
    (strView 2) (readerOf [(0x40, strObj 2)]) :=
  entryOK_of (strView_wf 2 (.inr (.inr rfl)))
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := [(0x40, strObj 2)]) (by decide))
      (by decide))
    (fun a ha hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp [strView, LeanHeap.Live, LeanHeap.ofList]
      · exact absurd (box_isScalar 1) hs)
    (fun q hq => by
      by_cases h : q = 0x40
      · subst h; simp [strView, LeanHeap.Live, LeanHeap.ofList]
      · simp [h] at hq)
    (fun _ h => h.elim) (fun _ h => nomatch h) (strView_storage 2 _)

/-- Its summary: the caller's string survives with its shape, and the
caller's reference is still counted. -/
example (E : RuntimeEnv A) (P : CallPolicy) :
    SameShape (strView 2).heap ((strView 2).heap.setRc 0x40 1) 0x40 := by
  obtain ⟨_, h⟩ := dropCapture_callPost E (fun _ => False) P (x := box 1) (by decide)
    (by unfold box addrSpace; decide) (strView_taskFree 2 _) (drop_shared (readerOf [(0x40, strObj 2)]))
  obtain ⟨-, -, -, -, -, hsh, -⟩ := h.summary entry_drop
  exact hsh 0x40 (.root (by simp))

/-- The caller's own reference keeps its drop domain across the call. -/
example (E : RuntimeEnv A) (P : CallPolicy) :
    DropStorage { strView 2 with heap := (strView 2).heap.setRc 0x40 1 }
      (0 < (fun q => if q = 0x40 then 1 else 0 : Nat → Nat) ·) := by
  obtain ⟨_, h⟩ := dropCapture_callPost E (fun _ => False) P (x := box 1) (by decide)
    (by unfold box addrSpace; decide) (strView_taskFree 2 _) (drop_shared (readerOf [(0x40, strObj 2)]))
  exact h.keeps_dropStorage entry_drop (strView_storage 2 _)

/-- The same at every observed state, here the one after the drop:
`CallPost.trace` holds for returns and aborts alike. -/
example (E : RuntimeEnv A) (P : CallPolicy) :
    ∃ t, CallInv A ⟨fun q => if q = 0x40 then 1 else 0, []⟩ (fun _ => False) t ∧
      SameShape (strView 2).heap t.view.heap 0x40 := by
  obtain ⟨t, h⟩ := dropCapture_callPost E (fun _ => False) P (x := box 1) (by decide)
    (by unfold box addrSpace; decide) (strView_taskFree 2 _) (drop_shared (readerOf [(0x40, strObj 2)]))
  obtain ⟨hI, hf⟩ := h.trace entry_drop t (List.mem_singleton_self t)
  exact ⟨t, hI, hf.shape 0x40 (.root (by simp))⟩

/-! ## A getter of a persistent global -/

/-- A callee that ignores a tagged-scalar argument and returns the
persistent string at 0x40, a declared global, with no RC call (EmitC
elides the increment of a persistent value): projected as a `retain` by
1, which leaves `m_rc` at 0. -/
theorem getter_callPost (E : RuntimeEnv A) (P : CallPolicy) (rd : ByteReader) :
    ∃ s, CallPost E (· = 0x40) P [box 0] (strView 0) rd ⟨[s], none⟩
      (.ok (0x40, { strView 0 with heap := (strView 0).heap.setRc 0x40 (incRefN 0 1) },
        writeBytes rd 0x40 (rcBytes (incRefN 0 1)))) := by
  have h0 : argRefs [box 0] = fun _ => 0 := by
    funext q; simp only [argRefs]; split
    · rfl
    · next h => exact List.count_eq_zero.mpr fun hm => h ((List.mem_singleton.mp hm) ▸ box_isScalar 0)
  refine ⟨_, by unfold addrSpace; decide, rfl, _,
    .step (.retain (a := 0x40) (n := 1) (.root (.inr rfl)) (by unfold addrSpace; decide)
      ⟨strObj 0, rfl, rfl, fun x hx => writeBytes_writesOnly rd 0x40 _ x (by simpa [rcBytes] using hx),
        writeBytes_bytesAt _ _ _⟩) (.refl _), rfl, rfl, ?_, rfl, rfl⟩
  funext q
  simp only [CallState.entry, h0, resultRefs]
  by_cases hq : q = 0x40
  · subst hq; simp [IsScalar]
  · simp [hq]

/-- The count stays persistent: the increment changes nothing. -/
example : incRefN 0 1 = 0 := incRefN_persistent 1 (by decide)

/-- Its entry: the global's variable holds a reference from outside. -/
theorem entry_getter : EntryOK A ⟨fun q => if q = 0x40 then 1 else 0, []⟩ (· = 0x40) [box 0]
    (strView 0) (readerOf [(0x40, strObj 0)]) :=
  entryOK_of (strView_wf 0 (.inl rfl))
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := [(0x40, strObj 0)]) (by decide))
      (by decide))
    (fun a ha hs => by
      simp only [List.mem_singleton] at ha; exact absurd (ha ▸ box_isScalar 0) hs)
    (fun q hq => by
      by_cases h : q = 0x40
      · subst h; simp [strView, LeanHeap.Live, LeanHeap.ofList]
      · simp [h] at hq)
    (fun g hg => by subst hg; decide) (fun _ h => nomatch h) (strView_storage 0 _)

/-- Its summary: the global comes back live, in a drop's domain. -/
example (E : RuntimeEnv A) (P : CallPolicy) : ∃ V', V'.heap.Live 0x40 ∧
    DropPre (fun q => (if q = 0x40 then 1 else 0) + resultRefs 0x40 q) (resultRefs 0x40) 0x40 V' := by
  obtain ⟨_, h⟩ := getter_callPost E P (readerOf [(0x40, strObj 0)])
  obtain ⟨-, -, hr, -⟩ := h.summary entry_getter
  refine ⟨_, (hr (by decide)).1, (hr (by decide)).2 (taskFree_of fun c o ho => ?_)⟩
  obtain ⟨o₀, h0, hb0, -, -⟩ := setRc_some ho
  obtain ⟨rfl, rfl⟩ := strView_heap 0 c o₀ h0
  rw [hb0]; simp [strObj]

/-! ## A zero-size allocation: reserved, then freed -/

/-- The view and reader after `mi_malloc(0)` reserved its block at
`0x1000` in an empty view. -/
def resvView : AllocView := { AllocView.ofHeap .empty with pending := [(0x1000, miMallocExtent 0)] }

/-- The states of `mi_malloc(0); mi_free_size(p, 0)` from an empty
view: the reservation, then its free. -/
def resvStates (rd : ByteReader) : List CallState :=
  [⟨resvView, rd, argRefs [box 0], [], [(0x1000, miMallocExtent 0)]⟩,
   ⟨{ resvView with pending := resvView.pending.erase (0x1000, miMallocExtent 0) }, rd,
     argRefs [box 0], [], [(0x1000, miMallocExtent 0)].erase (0x1000, miMallocExtent 0)⟩]

/-- The reservation (`MiMalloc`'s zero-size arm, under `RuntimeEnv.Reserve`). -/
theorem resv_step (rd : ByteReader) :
    CallStep (.anyRoom A) (fun _ => False) (CallState.entry [box 0] (.ofHeap .empty) rd)
      ⟨resvView, rd, argRefs [box 0], [], [(0x1000, miMallocExtent 0)]⟩ :=
  .reserve ⟨by decide, by decide, by decide,
    ⟨fun _ _ h => by simp [CallState.entry, AllocView.ofHeap, LeanHeap.empty] at h,
      fun _ h => by simp [CallState.entry, AllocView.ofHeap] at h,
      fun _ h => by simp [CallState.entry, AllocView.ofHeap] at h⟩, rfl, fun _ _ => rfl⟩

/-- `mi_malloc(0); mi_free_size(p, 0)` is a legal run that returns: the
reservation projects onto `reserve`, its free onto `freeReserved`. -/
theorem resv_free_callPost (P : CallPolicy) (rd : ByteReader) :
    CallPost (.anyRoom A) (fun _ => False) P [box 0] (.ofHeap .empty) rd ⟨resvStates rd, none⟩
      (.ok (box 0, { resvView with pending := [] }, rd)) :=
  ⟨by unfold addrSpace box; decide, rfl, _,
    .step (resv_step rd) (.step (.freeReserved List.mem_cons_self fun _ _ => rfl) (.refl _)),
    by simp [resvView], rfl, argRefs_singleton (box 0), rfl, by simp⟩

/-- The reservation is an allocator answer: the run follows an allocator
that answers the zero-size request with 0x1000, and not one that refuses
every request. -/
theorem resv_follows (rd : ByteReader) :
    (⟨resvStates rd, none⟩ : CallObs).Follows (CallState.entry [box 0] (.ofHeap .empty) rd)
      (fun _ n r => r = if n = 0 then some 0x1000 else none) := by
  refine ⟨⟨fun b hb => ?_, fun p hp => ?_, fun b hb => ?_, fun p hp => ?_, trivial⟩, fun n hn => nomatch hn⟩
  · simp [CallState.grant, CallState.entry] at hb
  · simp [CallState.reservation, CallState.entry] at hp; simp [hp]
  · simp [CallState.grant] at hb
  · simp [CallState.reservation] at hp

theorem resv_not_follows_refusing (rd : ByteReader) :
    ¬ (⟨resvStates rd, none⟩ : CallObs).Follows (CallState.entry [box 0] (.ofHeap .empty) rd)
      (fun _ _ r => r = none) := by
  rintro ⟨⟨-, h, -⟩, -⟩
  have := h 0x1000 (by simp [CallState.reservation, CallState.entry])
  cases this

/-- A call that reserves and returns without freeing the block does not:
its block would be left where no one can free it. -/
theorem resv_return_rejected (P : CallPolicy) (rd : ByteReader) (r : Nat) (V' : AllocView)
    (rd' : ByteReader) :
    ¬ CallPost (.anyRoom A) (fun _ => False) P [box 0] (.ofHeap .empty) rd
      ⟨[⟨resvView, rd, argRefs [box 0], [], [(0x1000, miMallocExtent 0)]⟩], none⟩ (.ok (r, V', rd')) := by
  rintro ⟨-, -, s, hrun, -, -, -, -, hresv⟩
  cases hrun with
  | step _ hrun => cases hrun; simp at hresv

/-- No call frees a block its caller reserved (`freeReserved` frees only
the call's own, `CallState.resv`): the invariant keeps the frame's
reserved blocks out of the call's (`CallInv.reserved_resv`), and an
entry has none of its own. -/
example {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s) {b : Nat × Nat}
    (hb : b ∈ F.reserved) : b ∉ s.resv := hI.reserved_resv b hb

end LeanObjectModelTests
