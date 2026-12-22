/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.RelySteps

/-!
# A split marking realizes the sequential marking contract

`MarkSplit` (`RelySteps.lean`) runs `lean_mark_mt` one iteration at a
time, a `Marking` record in `GState.marks` holding the walk's state
between them, so that other threads' steps interleave with it. This file
proves that the split steps are the sequential contract's, cut at its
iterations: run alone from its start, a marking's record and the view
and bytes track the sequential walk (`Marking.Tracks`), so that

- a marking that finishes leaves `MarkResults`' `ret` state: exactly the
  `MarkSet` written, its counts' bytes and nothing else
  (`Marking.Tracks.ret`, `MarkSplit.realize_ret`);
- a marking whose iteration makes a growth request that fails leaves
  `MarkResults`' `failed` state for that request, the state a caller
  catching `std::bad_alloc` sees (`MarkSplit.fail`'s record, kept as
  failed; `Marking.Tracks.failed`, `MarkSplit.realize_failed`). The
  caught failure is not a premise: it is `MarkResults`' `.failed` case,
  whose projection to an uncaught `Outcome` is the abort.

The run is alone (`MarkSplit.Solo`): every step is one of its record's
iterations, nothing else changing the view, as in the sequential walk;
it starts from the fresh record `MarkSplit.start` appends
(`MarkSplit.start_fresh`). The interleaved case of the call's own walk
is `MarkMtCall.lean`'s (`MarkMtCall.realize_ret`, compared on the objects
it marks); for another thread's marking this file does not prove the
interleaved case: the sequential contract fixes the heap `V₀`, while
other threads' steps change the heap outside the marking's reservation
between its iterations. Those steps, other than a marking step (of any
record) and a failed record's cleanup, leave the reserved objects alone
(`OtherStep.reserved`); a marking step leaves them alone only in a
laid-out heap with disjoint reservations (below). `MarkSplit.finish`
checks the marked objects' children directly, but a statement that the
result restricted to the reservation is the contract's on any
interleaving needs a locality theorem for `MarkResults` (the walk reads
only the reserved objects and the counts of the children it skips),
which is a follow-up.
Its byte frame is stated: `OtherStep.reserved` is keyed to every byte of
a reserved object's storage (`GState.Changed`), so a step other than a
marking step and a failed record's cleanup keeps those bytes
(`OtherStep.reserved_kept`). The rule does not exclude a marking step of
another record: without a laid-out heap it may write a reserved object's
bytes (an object of a disjoint reservation whose storage overlaps the
reserved one's unused capacity), so its frame is a theorem with that
premise: another record's marking step writes apart from the call's own
records' reservation when the reservations are disjoint
(`Discipline.disjoint`) and the heap laid out (`MarkSplit.callFree`,
`MarkSplit.Writes.agree`; for another thread's reservation the same
premises give the same frame, not stated here).
The realization theorems ask the starting heap to be encoded
(`Encodes`), which gives the walk lemmas' premises: a scalar root is not
in the heap (`Encodes.scalar_none`) and the objects' count words are
apart (`Encodes.countApart`).
-/

@[expose] public section

namespace LeanObjectModel

/-- A marking with no count written yet, from its root: the record a
split marking starts (`MarkSplit.start`). -/
def Marking.Fresh (r : Marking) : Prop :=
  r.todo = [r.root] ∧ r.cap = markWorklistInline ∧ r.reqs = [] ∧ r.done = [] ∧ r.failed = false

/-- The record `r` and the view `V` and bytes `rd` are where the
sequential walk from `r.root` over `V₀`'s heap is after some iterations
(`MarkRun` from `MarkWalk.start`): the record's worklist, capacity,
requests and written objects are the walk's, and the view and bytes are
`V₀` and `rd₀` with the counts of the written objects marked
(`MarkWrites`). -/
def Marking.Tracks (V₀ : AllocView) (rd₀ : ByteReader) (r : Marking) (V : AllocView)
    (rd : ByteReader) : Prop :=
  ∃ t : MarkWalk, MarkRun isUnshared markMtRc (.start V₀.heap r.root) t ∧
    r.todo = t.todo ∧ r.cap = t.cap ∧ r.reqs = t.reqs ∧ r.done = t.done ∧
    MarkWrites t.done markMtRc V₀ rd₀ V rd

theorem LeanHeap.markRc_append {H : LeanHeap} {f : Int → Int} {M₁ M₂ : List Nat}
    (hd : ∀ c ∈ M₂, c ∉ M₁) : (H.markRc M₁ f).markRc M₂ f = H.markRc (M₁ ++ M₂) f := by
  funext c
  by_cases h2 : c ∈ M₂
  · have h1 := hd c h2
    simp [LeanHeap.markRc, h1, h2]
  · by_cases h1 : c ∈ M₁ <;> simp [LeanHeap.markRc, h1, h2]

/-- Two markings' writes, of disjoint objects whose count words are
apart, are one marking's of both. -/
theorem MarkWrites.trans {M₁ M₂ : List Nat} {f : Int → Int} {V V₁ V₂ : AllocView}
    {rd rd₁ rd₂ : ByteReader} (h₁ : MarkWrites M₁ f V rd V₁ rd₁) (h₂ : MarkWrites M₂ f V₁ rd₁ V₂ rd₂)
    (hd : ∀ c ∈ M₂, c ∉ M₁) (hsep : ∀ a ∈ M₁, ∀ b ∈ M₂, a + 4 ≤ b ∨ b + 4 ≤ a) :
    MarkWrites (M₁ ++ M₂) f V rd V₂ rd₂ := by
  obtain ⟨rfl, hk₁, hb₁⟩ := h₁
  obtain ⟨rfl, hk₂, hb₂⟩ := h₂
  refine ⟨by simp only [LeanHeap.markRc_append hd], fun x hx => ?_, fun c hc o ho => ?_⟩
  · rw [hk₂ x fun c hc => hx c (List.mem_append_right _ hc),
      hk₁ x fun c hc => hx c (List.mem_append_left _ hc)]
  · rcases List.mem_append.mp hc with hc | hc
    · have hb := hb₁ c hc o ho
      intro i hi
      have hi4 : i < 4 := by simpa [rcBytes_length] using hi
      rw [hk₂ (c + i) fun b hb => by rcases hsep c hc b hb with e | e <;> omega]
      exact hb i hi
    · have ho' : (V.heap.markRc M₁ f) c = some o := by
        rw [LeanHeap.markRc_of_not_mem (hd c hc)]; exact ho
      exact hb₂ c hc o ho'

/-- A record with no count written tracks the walk's start. -/
theorem Marking.Fresh.tracks {r : Marking} (h : r.Fresh) (V : AllocView) (rd : ByteReader) :
    r.Tracks V rd V rd := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨.start V.heap r.root, .refl _, h1, h2, h3, h4, ?_, fun _ _ => rfl, fun _ h => by cases h⟩
  simp only [MarkWalk.start, LeanHeap.markRc_nil]

variable {A : AddrProfile}

/-- The record an iteration leaves (`MarkSplit.step`). -/
def Marking.iter (r : Marking) (t : MarkWalk) : Marking :=
  { r with todo := t.todo, cap := t.cap, reqs := t.reqs, done := t.done }

/-- The record's walk over a tracked view is the walk's state. -/
theorem Marking.Tracks.walk {V₀ : AllocView} {rd₀ : ByteReader} {r : Marking} {V : AllocView}
    {rd : ByteReader} (hw : IsScalar r.root → V₀.heap r.root = none) (h : r.Tracks V₀ rd₀ V rd) :
    ∃ t, MarkRun isUnshared markMtRc (.start V₀.heap r.root) t ∧ r.walk V.heap = t ∧
      MarkWrites t.done markMtRc V₀ rd₀ V rd := by
  obtain ⟨t, hr, h1, h2, h3, h4, hW⟩ := h
  refine ⟨t, hr, ?_, hW⟩
  have hh := (MarkRun.heap_eq (fun _ h => isUnshared_markMtRc h) hw hr).1
  have hV : V.heap = t.heap := by rw [hW.1, hh]
  cases t; simp only [Marking.walk, hV, h1, h2, h3, h4]

/-- One iteration of a tracked record, its counts' writes exactly the
iteration's (`MarkSplit.step`), keeps it tracked. -/
theorem Marking.Tracks.iter {V₀ : AllocView} {rd₀ : ByteReader} {r : Marking} {V V' : AllocView}
    {rd rd' : ByteReader} {t' : MarkWalk} (hw : IsScalar r.root → V₀.heap r.root = none)
    (hsep : ∀ a b oa ob, V₀.heap a = some oa → V₀.heap b = some ob → a ≠ b →
      a + 4 ≤ b ∨ b + 4 ≤ a)
    (h : r.Tracks V₀ rd₀ V rd) (hst : MarkStep isUnshared markMtRc (r.walk V.heap) t')
    (hW' : MarkWrites (t'.done.drop r.done.length) markMtRc V rd V' rd') :
    MarkRun isUnshared markMtRc (.start V₀.heap r.root) t' ∧
      MarkWrites t'.done markMtRc V₀ rd₀ V' rd' ∧ (r.iter t').Tracks V₀ rd₀ V' rd' := by
  obtain ⟨t, hr, hwk, hW⟩ := h.walk hw
  rw [hwk] at hst
  have hr' := hr.snoc hst
  obtain ⟨u, hu⟩ := hst.done_prefix
  have hdone : r.done = t.done := by rw [← hwk]; rfl
  rw [hdone, ← hu, List.drop_left] at hW'
  obtain ⟨-, hnd, hsound⟩ := MarkRun.heap_eq (fun _ h => isUnshared_markMtRc h) hw hr'
  rw [← hu] at hnd hsound
  have hd : ∀ c ∈ u, c ∉ t.done := fun c hc hc' =>
    (List.nodup_append.mp hnd).2.2 c hc' c hc rfl
  have hs : ∀ a ∈ t.done, ∀ b ∈ u, a + 4 ≤ b ∨ b + 4 ≤ a := fun a ha b hb => by
    obtain ⟨oa, hoa, -⟩ := (hsound a (List.mem_append_left _ ha)).live
    obtain ⟨ob, hob, -⟩ := (hsound b (List.mem_append_right _ hb)).live
    exact hsep a b oa ob hoa hob fun e => hd b hb (e ▸ ha)
  have hW₂ : MarkWrites t'.done markMtRc V₀ rd₀ V' rd' := by
    rw [← hu]; exact hW.trans hW' hd hs
  exact ⟨hr', hW₂, t', hr', rfl, rfl, rfl, rfl, hW₂⟩

/-- **A tracked record with an empty worklist is the contract's return**:
the view and bytes are `MarkResults`' `ret` state from `V₀` and `rd₀`,
the objects written a `MarkSet`. -/
theorem Marking.Tracks.ret {V₀ : AllocView} {rd₀ : ByteReader} {r : Marking} {V : AllocView}
    {rd : ByteReader} (hw : IsScalar r.root → V₀.heap r.root = none) (h : r.Tracks V₀ rd₀ V rd)
    (he : r.todo = []) : MarkResults isUnshared markMtRc r.root V₀ rd₀ (.ret V rd) := by
  obtain ⟨t, hr, h1, -, -, -, hW⟩ := h
  rw [h1] at he
  exact ⟨t.done, (MarkRun.complete (fun _ h => isUnshared_markMtRc h) hw hr he).1, hW⟩

/-- **An iteration of a tracked record whose pushes make a growth
request is the contract's failure at that request**: the view and bytes
after it are `MarkResults`' `failed` state for the request that
fails, any one the iteration makes (`k`, between the requests before it
and those after its pushes), the state a caller that catches `std::bad_alloc` sees. -/
theorem Marking.Tracks.failed {V₀ : AllocView} {rd₀ : ByteReader} {r : Marking} {V V' : AllocView}
    {rd rd' : ByteReader} {t' : MarkWalk} (hw : IsScalar r.root → V₀.heap r.root = none)
    (hsep : ∀ a b oa ob, V₀.heap a = some oa → V₀.heap b = some ob → a ≠ b →
      a + 4 ≤ b ∨ b + 4 ≤ a)
    (h : r.Tracks V₀ rd₀ V rd) (hst : MarkStep isUnshared markMtRc (r.walk V.heap) t')
    {k : Nat} (hreq : r.reqs.length < k ∧ k ≤ t'.reqs.length)
    (hW' : MarkWrites (t'.done.drop r.done.length) markMtRc V rd V' rd') :
    MarkResults isUnshared markMtRc r.root V₀ rd₀ (.failed k V' rd') := by
  obtain ⟨-, hW₂, -⟩ := h.iter hw hsep hst hW'
  obtain ⟨t, hr, hwk, -⟩ := h.walk hw
  have hreqs : r.reqs = t.reqs := by rw [← hwk]; rfl
  rw [hwk] at hst
  exact ⟨t', ⟨t, hr, hst, by rw [← hreqs]; exact hreq.1, hreq.2⟩, hW₂⟩

/-! ## The split marking's own steps, alone -/

/-- A run of a split marking's own steps on its record at `i`, alone:
each a `MarkSplit` iteration (`step`) of that record, every other record
and the record count kept. -/
inductive MarkSplit.Solo (A : AddrProfile) (Q : Nat → Prop) (i : Nat) : GState → GState → Prop
  | refl (s : GState) : MarkSplit.Solo A Q i s s
  | step {s s' s'' : GState} : MarkSplit A Q s s' → s'.marks.length = s.marks.length →
      (∀ j, j ≠ i → s'.marks[j]? = s.marks[j]?) → MarkSplit.Solo A Q i s' s'' →
      MarkSplit.Solo A Q i s s''

/-- A step that keeps the record count and every record but the `i`-th
is an iteration of the `i`-th (its growth requests, if any, met), or
its failure. -/
theorem MarkSplit.on {Q : Nat → Prop} {s s' : GState} {i : Nat} (h : MarkSplit A Q s s')
    (hl : s'.marks.length = s.marks.length) (hj : ∀ j, j ≠ i → s'.marks[j]? = s.marks[j]?) :
    ∃ r t, s.marks[i]? = some r ∧ r.failed = false ∧
      MarkStep isUnshared markMtRc (r.walk s.V.heap) t ∧
      MarkWrites (t.done.drop r.done.length) markMtRc s.V s.rd s'.V s'.rd ∧
      (s'.marks[i]? = some (r.iter t) ∨
        ∃ k, (r.reqs.length < k ∧ k ≤ t.reqs.length) ∧
          s'.marks[i]? =
            some { r.iter t with todo := [], cap := 0, reqs := t.reqs.take k, failed := true }) := by
  -- the record an iteration of record `j` leaves differs from it
  have hne : ∀ {r : Marking} {t : MarkWalk} {x : Nat} {rest : List Nat}, r.todo = x :: rest →
      MarkStep isUnshared markMtRc (r.walk s.V.heap) t → r.iter t ≠ r := fun {r t x rest} he hst e => by
    have htd : t.todo = r.todo := congrArg Marking.todo e
    have hdn : t.done = r.done := congrArg Marking.done e
    cases hst with
    | skip h1 => simp only [Marking.walk] at h1 htd; rw [h1] at htd; simp at htd
    | mark h1 _ _ _ =>
      rw [(MarkWalk.foldl_push _ _).2.1] at hdn
      have := congrArg List.length hdn
      simp only [Marking.walk, List.length_append, List.length_singleton] at this
      omega
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk] at hl; simp at hl
  | finish hi _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk, List.length_eraseIdx_of_lt (List.getElem?_eq_some_iff.mp hi).1] at hl
    have := (List.getElem?_eq_some_iff.mp hi).1; omega
  | @step j r t x rest _ hi hfl htd hst _ _ _ hW _ _ _ _ _ _ hmk =>
    have hji : j = i := Classical.byContradiction fun e => by
      have := hj j e
      rw [hmk, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hi] at this
      exact hne htd hst (Option.some.inj this)
    subst hji
    refine ⟨r, t, hi, hfl, hst, hW, .inl ?_⟩
    rw [hmk, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1]; rfl
  | @fail j r t x rest _ k hi hfl htd hst hreq _ _ _ hW _ _ _ _ _ _ hmk =>
    have hji : j = i := Classical.byContradiction fun e => by
      have := hj j e
      rw [hmk, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1, hi] at this
      have := congrArg Marking.failed (Option.some.inj this)
      simp [hfl] at this
    subst hji
    refine ⟨r, t, hi, hfl, hst, hW, .inr ⟨k, hreq, ?_⟩⟩
    rw [hmk, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1]; rfl


/-- Where a run alone leaves the record at `i`: there, from the same
root, and either tracking the sequential walk (not failed) or failed in
`MarkResults`' `failed` state for some request. -/
def MarkSplit.SoloAt (i root : Nat) (V₀ : AllocView) (rd₀ : ByteReader) (s : GState) : Prop :=
  ∃ r, s.marks[i]? = some r ∧ r.root = root ∧
    ((r.failed = false ∧ r.Tracks V₀ rd₀ s.V s.rd) ∨
      (r.failed = true ∧
        MarkResults isUnshared markMtRc root V₀ rd₀ (.failed r.reqs.length s.V s.rd)))

/-- A run alone keeps `SoloAt`: each iteration keeps the record tracked
(`Marking.Tracks.iter`), a failing one leaves the `failed` state
(`Marking.Tracks.failed`), and nothing iterates a failed record. -/
theorem MarkSplit.Solo.soloAt {Q : Nat → Prop} {i root : Nat} {V₀ : AllocView}
    {rd₀ : ByteReader} {s s' : GState} (hw : IsScalar root → V₀.heap root = none)
    (hsep : ∀ a b oa ob, V₀.heap a = some oa → V₀.heap b = some ob → a ≠ b →
      a + 4 ≤ b ∨ b + 4 ≤ a)
    (h : MarkSplit.Solo A Q i s s') (h₀ : MarkSplit.SoloAt i root V₀ rd₀ s) :
    MarkSplit.SoloAt i root V₀ rd₀ s' := by
  induction h with
  | refl => exact h₀
  | step hs hl hj _ ih =>
    apply ih
    obtain ⟨r, t, hi, hfl, hst, hW, hout⟩ := MarkSplit.on hs hl hj
    obtain ⟨r₀, hi₀, hroot, hcase⟩ := h₀
    rw [hi] at hi₀
    cases Option.some.inj hi₀
    rcases hcase with ⟨-, htr⟩ | ⟨hf, -⟩
    · have hw' : IsScalar r.root → V₀.heap r.root = none := hroot ▸ hw
      rcases hout with hout | ⟨k, hreq, hout⟩
      · exact ⟨_, hout, hroot, .inl ⟨hfl, (htr.iter hw' hsep hst hW).2.2⟩⟩
      · have := htr.failed hw' hsep hst hreq hW
        rw [hroot] at this
        refine ⟨_, hout, hroot, .inr ⟨rfl, ?_⟩⟩
        have hk : (t.reqs.take k).length = k := by rw [List.length_take]; omega
        simp only [hk]; exact this
    · rw [hfl] at hf; cases hf

/-- An encoded heap's objects' count words are apart: distinct objects
do not overlap and each has a header (`Obj.extent_ge`). -/
theorem Encodes.countApart {H : LeanHeap} {rd : ByteReader} (hE : Encodes A H rd) :
    ∀ a b oa ob, H a = some oa → H b = some ob → a ≠ b → a + 4 ≤ b ∨ b + 4 ≤ a :=
  fun a b oa ob ha hb hab => by
    have h8a := Obj.extent_ge (hE.objAt ha).2.1
    have h8b := Obj.extent_ge (hE.objAt hb).2.1
    rcases hE.2.2 a b oa ob ha hb hab with h | h <;> omega

/-- The record a marking's start appends is fresh, over the view and
bytes it starts from: the step that adds a record is `MarkSplit.start`,
which writes nothing. -/
theorem MarkSplit.start_fresh {Q : Nat → Prop} {s s' : GState} (h : MarkSplit A Q s s')
    (hl : s.marks.length < s'.marks.length) :
    ∃ r, s'.marks[s.marks.length]? = some r ∧ r.Fresh ∧ (s.V.heap r.root).isSome ∧
      s'.V = s.V ∧ s'.rd = s.rd := by
  cases h with
  | @start w _ M parked byCall hw _ _ _ _ _ hV hrd _ _ _ _ _ _ hmk =>
    refine ⟨⟨w, M, [w], markWorklistInline, [], [], false, parked, byCall, none⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp [hw], hV, hrd⟩
    rw [hmk, List.getElem?_append_right (Nat.le_refl _)]; simp
  | step hi _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk, List.length_set] at hl; omega
  | fail hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmk => rw [hmk, List.length_set] at hl; omega
  | @finish j _ _ _ _ _ _ _ _ _ _ _ _ _ hmk =>
    rw [hmk] at hl; have := List.length_eraseIdx_le s.marks j; omega

/-- **A split marking run alone to its end realizes the sequential
contract's return**: from a fresh record at `i` (`MarkSplit.start`'s)
over the view `s.V` and bytes `s.rd`, a run of its iterations alone
reaching a record with an empty worklist leaves `MarkResults`' `ret`
state from `s.V` and `s.rd`, its marked objects a `MarkSet`, the state
`MarkSplit.finish` then erases the record from. -/
theorem MarkSplit.realize_ret {Q : Nat → Prop} {i : Nat} {s s' : GState} {r r' : Marking}
    (hE : Encodes A s.V.heap s.rd)
    (hi : s.marks[i]? = some r) (hr : r.Fresh) (h : MarkSplit.Solo A Q i s s')
    (hi' : s'.marks[i]? = some r') (he : r'.todo = []) (hf : r'.failed = false) :
    MarkResults isUnshared markMtRc r.root s.V s.rd (.ret s'.V s'.rd) := by
  obtain ⟨r₁, hi₁, hroot, hcase⟩ :=
    h.soloAt (hE.scalar_none) hE.countApart ⟨r, hi, rfl, .inl ⟨hr.2.2.2.2, hr.tracks s.V s.rd⟩⟩
  rw [hi'] at hi₁
  cases Option.some.inj hi₁
  rcases hcase with ⟨-, htr⟩ | ⟨hf', -⟩
  · have := htr.ret (hroot ▸ hE.scalar_none) he
    rwa [hroot] at this
  · rw [hf] at hf'; cases hf'

/-- **A split marking run alone to a failed growth request realizes the
sequential contract's failure**: from a fresh record at `i` over `s.V`
and `s.rd`, a run of its iterations alone reaching a failed record
(`MarkSplit.fail`'s) leaves `MarkResults`' `failed` state for some
request the record names as its last (`r'.reqs.length`: `MarkSplit.fail`
keeps the requests up to the failing one) from `s.V` and `s.rd`, the
state a caller catching `std::bad_alloc` sees. -/
theorem MarkSplit.realize_failed {Q : Nat → Prop} {i : Nat} {s s' : GState} {r r' : Marking}
    (hE : Encodes A s.V.heap s.rd)
    (hi : s.marks[i]? = some r) (hr : r.Fresh) (h : MarkSplit.Solo A Q i s s')
    (hi' : s'.marks[i]? = some r') (hf : r'.failed = true) :
    MarkResults isUnshared markMtRc r.root s.V s.rd (.failed r'.reqs.length s'.V s'.rd) := by
  obtain ⟨r₁, hi₁, -, hcase⟩ :=
    h.soloAt (hE.scalar_none) hE.countApart ⟨r, hi, rfl, .inl ⟨hr.2.2.2.2, hr.tracks s.V s.rd⟩⟩
  rw [hi'] at hi₁
  cases Option.some.inj hi₁
  rcases hcase with ⟨hf', -⟩ | ⟨-, hk⟩
  · rw [hf] at hf'; cases hf'
  · exact hk

end LeanObjectModel
