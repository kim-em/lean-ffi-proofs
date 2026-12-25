/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.CallSummary
public import LeanObjectModel.FreeFacts

/-!
# Moving between call states (under the operation rules)

Facts about the call invariant (`CallInv`, `CallSummary.lean`) outside
the operations of a run: the steps the runtime makes around a call of a
closure's code (`lean_apply_*`'s release of the closure, and
over-application's retirement and release after the call), and moving
references between the call's tokens and its caller's frame. Everything
here is proved; `Closure.lean` and `ClosureArity.lean` use it to derive
the entry state of a closure's code from its caller's (`EntryOK`), so
that the code's effect contract (`CallPost`) and its summary apply.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- The invariant depends on the tokens only through their counts. -/
theorem CallInv.of_held {F : CallFrame} {G : Nat → Prop} {V : AllocView} {rd : ByteReader}
    {held held' : Nat → Nat} {raw resv : List (Nat × Nat)} (e : ∀ q, held q = held' q)
    (h : CallInv A F G ⟨V, rd, held, raw, resv⟩) : CallInv A F G ⟨V, rd, held', raw, resv⟩ := by
  have : held = held' := funext e
  subst this; exact h

/-- A call that may read fewer globals keeps the invariant of one that
may read more: a callee's declared globals among its caller's. -/
theorem CallInv.restrictGlobals {F : CallFrame} {G G' : Nat → Prop} {s : CallState}
    (hI : CallInv A F G s) (hsub : ∀ g, G' g → G g) : CallInv A F G' s :=
  { hI with
    globals := fun g h => hI.globals g (hsub g h)
    storage := fun c hc => hI.storage c (hc.mono_roots fun _ hq => hq.imp_right (hsub _)) }

/-- A call that reads no global keeps the invariant of one that may. -/
theorem CallInv.no_globals {F : CallFrame} {G : Nat → Prop} {s : CallState} (hI : CallInv A F G s) :
    CallInv A F (fun _ => False) s :=
  hI.restrictGlobals fun _ h => h.elim

/-- Reachability from a union of roots is from one of them. -/
theorem Reachable.or_roots {H : LeanHeap} {R R' : Nat → Prop} {c : Nat}
    (h : Reachable H (fun q => R q ∨ R' q) c) : Reachable H R c ∨ Reachable H R' c := by
  induction h with
  | root h => exact h.imp .root .root
  | edge _ ha hb ih => exact ih.imp (fun h => .edge h ha hb) (fun h => .edge h ha hb)

/-- Back to the caller's globals: a state of a call with globals `G'`
(fewer, say) is one of a call with the caller's `G`, when each of `G` is the
frame's and what `G` reaches is in a drop's storage (both of which the
callee keeps, `CallPost.keeps_dropStorage_of`). -/
theorem CallInv.widenGlobals {F : CallFrame} {G G' : Nat → Prop} {s : CallState}
    (hI : CallInv A F G' s) (hG : ∀ g, G g → 0 < F.ext g)
    (hS : DropStorage s.view G) : CallInv A F G s :=
  { hI with
    globals := hG
    storage := fun c hc => by
      rcases Reachable.or_roots hc with h | h
      · exact hI.storage c (h.mono_roots fun _ hq => .inl hq)
      · exact hS c h }

/-- References `e` the call holds move to its frame: the caller keeps
them through the call. -/
theorem CallInv.frame_out {F : CallFrame} {G : Nat → Prop} {V : AllocView} {rd : ByteReader}
    {held e : Nat → Nat} {raw resv : List (Nat × Nat)} (hI : CallInv A F G ⟨V, rd, fun q => held q + e q, raw, resv⟩) :
    CallInv A ⟨fun q => F.ext q + e q, F.reserved⟩ G ⟨V, rd, held, raw, resv⟩ := by
  refine ⟨hI.wf, hI.sound.mono fun x _ => by dsimp only; omega, fun q (hq : 0 < held q) =>
    hI.held_live q (show 0 < held q + e q by omega), fun q hq => ?_, fun g hg => by have := hI.globals g hg; dsimp only; omega,
    hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, fun c hc => hI.storage c
      (hc.mono_roots fun q hq => hq.imp_left fun (h : 0 < held q) =>
        show 0 < held q + e q by omega), hI.resv_nodup, hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩
  have hq : 0 < F.ext q + e q := hq
  by_cases h : 0 < F.ext q
  · exact hI.ext_live q h
  · exact hI.held_live q (show 0 < held q + e q by omega)

/-- And back: references `e` the frame kept through a call return to the
caller's tokens, when what they reach is in the domain of a drop and the
frame without them still refers to every global. -/
theorem CallInv.frame_in {F : CallFrame} {G : Nat → Prop} {V : AllocView} {rd : ByteReader}
    {held e : Nat → Nat} {raw resv : List (Nat × Nat)}
    (hI : CallInv A ⟨fun q => F.ext q + e q, F.reserved⟩ G ⟨V, rd, held, raw, resv⟩)
    (hG : ∀ g, G g → 0 < F.ext g) (hS : DropStorage V (0 < e ·)) :
    CallInv A F G ⟨V, rd, fun q => held q + e q, raw, resv⟩ := by
  refine ⟨hI.wf, hI.sound.mono fun x _ => by dsimp only; omega, fun q hq => ?_, fun q hq =>
    hI.ext_live q (by dsimp only; omega), hG, hI.raw_nodup, hI.raw_pending, hI.raw_packable,
    hI.reserved, fun c hc => ?_, hI.resv_nodup, hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩
  · dsimp only at hq
    by_cases h : 0 < held q
    · exact hI.held_live q h
    · exact hI.ext_live q (by dsimp only; omega)
  · have hc' : Reachable V.heap (fun q => (0 < held q ∨ G q) ∨ 0 < e q) c :=
      hc.mono_roots fun q hq => by
        rcases hq with hq | hq
        · by_cases h : 0 < held q
          · exact .inl (.inl h)
          · exact .inr (by dsimp only at hq; omega)
        · exact .inl (.inr hq)
    rcases hc'.or_roots with h | h
    · exact hI.storage c h
    · exact hS c h

/-- `lean_inc` of each of the references `ws` (`IncEach`), each an object
the call can read, keeps the invariant: the call gains the references. -/
theorem CallInv.incEach {F : CallFrame} {G : Nat → Prop} {V V' : AllocView} {rd rd' : ByteReader}
    {held : Nat → Nat} {raw resv : List (Nat × Nat)} {ws : List Nat} (hI : CallInv A F G ⟨V, rd, held, raw, resv⟩)
    (hws : ∀ c ∈ ws, V.heap.Live c ∧ Reachable V.heap (fun q => 0 < held q ∨ G q) c)
    (h : IncEach ws V rd V' rd') : CallInv A F G ⟨V', rd', fun q => held q + ws.count q, raw, resv⟩ := by
  have hwf := hI.wf.incEach h
  have hB := (IncEach.rcBalanced hI.wf h).1
  have hS' := RCSoundMT.of_rcBalanced hI.sound hB fun x => Nat.zero_le _
  obtain ⟨rfl, -, -⟩ := h
  have hlive : ∀ c, LeanHeap.Live (fun c => (V.heap c).map fun o =>
      (({ o.1 with rc := incIter o.1.rc (ws.count c) } : ObjHdr), o.2)) c ↔ V.heap.Live c := by
    intro c; simp only [LeanHeap.Live]; cases V.heap c <;> simp
  have htrk : ∀ c o', ((V.heap c).map fun o =>
      (({ o.1 with rc := incIter o.1.rc (ws.count c) } : ObjHdr), o.2)) = some o' →
      (rcKind o'.1.rc).logical.isSome → ∃ o, V.heap c = some o ∧ (rcKind o.1.rc).logical.isSome ∧
        o'.2 = o.2 ∧ Obj.extent o' = Obj.extent o := by
    intro c o' ho' ht
    obtain ⟨hd, b, h0, rfl⟩ := incHeap_some ho'
    refine ⟨(hd, b), h0, ?_, rfl, Obj.extent_of_other _ rfl⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨m₀, hm₀, -⟩ := (incIter_countStep (Obj.rcRange (hI.wf.1.1 c _ h0).2.1)
      (ws.count c)).1.logical (n' := m) hm
    simp [hm₀]
  refine ⟨hwf, hS'.mono fun x hx => ?_, fun q hq => (hlive q).mpr ?_,
    fun q hq => (hlive q).mpr (hI.ext_live q hq), hI.globals, hI.raw_nodup, hI.raw_pending,
    hI.raw_packable, hI.reserved, ?_, hI.resv_nodup, hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩
  · have : V.heap x ≠ none := by
      have := (hlive x).mp hx; simp only [LeanHeap.Live] at this
      intro h0; rw [h0] at this; cases this
    have hs : (V.heap x).isSome := by cases h : V.heap x <;> simp_all
    simp only [this, ite_false, hs, ite_true]; omega
  · dsimp only at hq
    by_cases h : 0 < held q
    · exact hI.held_live q h
    · exact (hws q (List.count_pos_iff.mp (by omega))).1
  · refine hI.storage.transfer (Q := fun _ => False) (fun c hc => .inl ?_) (fun _ _ h => h.elim)
      (fun c o' ho' ht _ _ => htrk c o' ho' ht) fun c n' _ _ hn => hn
    refine hc.lift (fun c hc => ?_) fun a' o' b ha' hb hp => ?_
    · rcases hc with hc | hc
      · dsimp only at hc
        by_cases h : 0 < held c
        · exact .root (.inl h)
        · exact (hws c (List.count_pos_iff.mp (by omega))).2
      · exact .root (.inr hc)
    · obtain ⟨hd, b', h0, rfl⟩ := incHeap_some ha'
      exact .edge hp h0 hb

/-- A return leaves the call holding exactly its result: the state it
returns in is an entry state of a call on the result alone. -/
theorem CallPost.entryOK_result {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs}
    (hentry : EntryOK A F G args V rd) (h : CallPost E G P args V rd obs (.ok (r, V', rd'))) :
    EntryOK A F G [r] V' rd' := by
  obtain ⟨-, -, s, hrun, rfl, rfl, hheld, hraw, hresv⟩ := h
  obtain ⟨hI, -, -⟩ := hrun.summary hentry
  have e : s = ⟨s.view, s.bytes, s.held, s.raw, s.resv⟩ := rfl
  rw [e, hheld, hraw, hresv] at hI
  exact CallInv.of_held (fun q => by
    simp only [argRefs, resultRefs, List.count_singleton]
    by_cases hq : IsScalar q
    · have : ¬ (q = r ∧ ¬ IsScalar r) := fun ⟨e, h⟩ => h (e ▸ hq)
      simp [hq, this]
    · by_cases hqr : q = r
      · subst hqr; simp [hq]
      · simp [hq, hqr, Ne.symm hqr]) hI

/-- Tokens depend on the argument words only through how often each
non-scalar word occurs. -/
theorem argRefs_congr {l l' : List Nat} (h : ∀ q, ¬ IsScalar q → l.count q = l'.count q) :
    argRefs l = argRefs l' := by
  funext q; simp only [argRefs]; split
  · rfl
  · exact h q ‹_›

/-- A reserved block the call's frame keeps (`F.reserved`), once freed
by the caller after the call (`mi_free`, writing only the block), is no
longer reserved: the invariant holds of the frame without it. -/
theorem CallInv.unreserve {F : CallFrame} {G : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {held : Nat → Nat} {p n : Nat}
    (hI : CallInv A ⟨F.ext, (p, n) :: F.reserved⟩ G ⟨V, rd, held, [], []⟩) (hnot : (p, n) ∉ F.reserved)
    (hw : WritesOnly rd rd' p n) :
    CallInv A F G ⟨{ V with pending := V.pending.erase (p, n) }, rd', held, [], []⟩ := by
  have hp : (p, n) ∈ V.pending := (hI.reserved _ List.mem_cons_self).1
  refine ⟨hI.wf.freePending hp hw, hI.sound, hI.held_live, hI.ext_live, hI.globals, List.nodup_nil,
    (fun _ h => nomatch h), (fun _ h => nomatch h), fun b hb => ⟨?_, List.not_mem_nil⟩, hI.storage,
    List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ h => nomatch h⟩
  have hbp : b ≠ (p, n) := fun e => hnot (e ▸ hb)
  exact (List.mem_erase_of_ne hbp).mpr (hI.reserved b (List.mem_cons_of_mem _ hb)).1

/-- The caller's references keep the storage conditions of a drop for
any roots among them (`CallPost.keeps_dropStorage` for some of the
frame's references). -/
theorem CallPost.keeps_dropStorage_of {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {obs : CallObs} {R : Nat → Prop} (hR : ∀ q, R q → 0 < F.ext q) (hentry : EntryOK A F G args V rd)
    (h : CallPost E G P args V rd obs (.ok (r, V', rd'))) (hS : DropStorage V R) : DropStorage V' R := by
  obtain ⟨-, -, s, hrun, rfl, rfl, -, -⟩ := h
  obtain ⟨-, hf, -⟩ := hrun.summary hentry
  intro c hc o' ho' ht
  have hback : Reachable V.heap R c := by
    refine hc.lift (P := fun c => Reachable V.heap R c) (fun q hq => .root hq) fun a o b ha hb ih => ?_
    have hpa : Protected F V.heap a := ih.mono_roots hR
    obtain ⟨o₀, h0, -, -⟩ := SameShape.some (H := s.view.heap) (H' := V.heap) (hf.shape a hpa).symm ha
    exact .edge ih h0 hb
  have hc0 : Protected F V.heap c := hback.mono_roots hR
  obtain ⟨o, ho, hto⟩ := hf.tracked c o' hc0 ho' ht
  have hsh := hf.shape c hc0
  have he := hsh.extent ho ho'
  have hb : o'.2 = o.2 := by
    unfold SameShape at hsh; rw [ho, ho'] at hsh
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    exact hsh.2.2.symm
  obtain ⟨hab, hpk⟩ := hS c hback o ho hto
  exact ⟨hab.transfer hb he fun n hn => hf.blocks c n hc0 hn, hpk⟩

/-- **A call with fewer globals returns to its caller's**: from the
caller's entry state with globals `G`, a return of a callee whose
globals `G'` are among them (a code's declared globals among the
caller's) is the caller's state with the result's reference, under `G`
again: the callee keeps the drop storage of what `G` reaches, the frame
referring to each of `G`. -/
theorem CallPost.entryOK_result_of {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {obs : CallObs}
    (hentry : EntryOK A F G args V rd) (hsub : ∀ g, G' g → G g)
    (h : CallPost E G' P args V rd obs (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  have hE' : EntryOK A F G' args V rd := hentry.restrictGlobals hsub
  refine CallInv.widenGlobals (CallPost.entryOK_result hE' h) hentry.globals ?_
  exact CallPost.keeps_dropStorage_of hentry.globals hE' h fun c hc =>
    hentry.storage c (hc.mono_roots fun _ hq => .inr hq)

/-! ## Allocation attempts (the observation's, in order) -/

/-- A step that lengthens the raw blocks by one at the head is an
allocation, and the block it adds is a packable, positive request
mimalloc may grant, of fresh storage. -/
theorem CallStep.grant_alloc {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState}
    (h : CallStep E G s t) :
    ∀ b ∈ s.grant t, Packable b.1 ∧ 0 < b.2 ∧ b.1 + b.2 ≤ A.top ∧ b.2 ≤ mallocMax ∧ E.Fresh b.1 b.2 := by
  intro b hb
  unfold CallState.grant at hb
  split at hb
  · rename_i hc
    cases h with
    | alloc hpk hn hm hal =>
      simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hb
      subst hb; exact ⟨hpk, hal.1, hn, hm, hal.2.1⟩
    | @publish p o =>
      have := List.length_erase_le (l := s.raw) (a := (p, o.extent)); simp only at hc; omega
    | @freeRaw p n =>
      have := List.length_erase_le (l := s.raw) (a := (p, n)); simp only at hc; omega
    | _ => simp only at hc; omega
  · simp at hb

/-- Every block granted along a legal run is a packable, positive
request mimalloc may grant, of fresh storage. -/
theorem LegalRun.grants_ok {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState}
    {tr : List CallState} (h : LegalRun E G s tr t) :
    ∀ b ∈ s.grants tr, Packable b.1 ∧ 0 < b.2 ∧ b.1 + b.2 ≤ A.top ∧ b.2 ≤ mallocMax ∧ E.Fresh b.1 b.2 := by
  induction h with
  | refl => intro b hb; simp [CallState.grants] at hb
  | step hs _ ih =>
    intro b hb
    simp only [CallState.grants, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hs.grant_alloc b hb
    · exact ih b hb

/-- The requests of a call's observation that are not size rejections
are positive and within the user address space: each granted block's, and the
request of a resource failure (proved of the observation's allocation
attempts, in place of declared sizes). -/
theorem CallPost.requests_ok {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {obs : CallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : CallPost E G P args V rd obs out) :
    (∀ b ∈ (CallState.entry args V rd).grants obs.states,
      Packable b.1 ∧ 0 < b.2 ∧ b.1 + b.2 ≤ A.top ∧ b.2 ≤ mallocMax ∧ E.Fresh b.1 b.2) ∧
    ∀ n, obs.ending = some (.outOfMemory n) → 0 < n ∧ n ≤ oomMax A := by
  match out, h with
  | .ok _, ⟨_, hnone, _, hrun, _⟩ =>
    exact ⟨hrun.grants_ok, fun n hn => by rw [hnone] at hn; cases hn⟩
  | .abort, ⟨⟨_, hrun⟩, why, hwhy, hp⟩ =>
    refine ⟨hrun.grants_ok, fun n hn => ?_⟩
    rw [hwhy] at hn; cases hn; exact hp

/-! ## Sequential calls with marks (SEQMARK)

The results above for a sequential call observed as events
(`SCallPost`): its own `lean_mark_mt`s among its operations. -/

/-- `CallPost.entryOK_result` for a sequential call's observation as
events. -/
theorem SCallPost.entryOK_result {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {F : CallFrame}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hentry : EntryOK A F G args V rd) (h : SCallPost E G P args V rd io (.ok (r, V', rd'))) :
    EntryOK A F G [r] V' rd' := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, hheld, hraw, hresv⟩, hseq, -⟩ := h
  obtain ⟨hI, -, -⟩ := hrun.seqSummary hentry hseq
  have e : s = ⟨s.view, s.bytes, s.held, s.raw, s.resv⟩ := rfl
  rw [e, hheld, hraw, hresv] at hI
  exact CallInv.of_held (fun q => by
    simp only [argRefs, resultRefs, List.count_singleton]
    by_cases hq : IsScalar q
    · have : ¬ (q = r ∧ ¬ IsScalar r) := fun ⟨e, h⟩ => h (e ▸ hq)
      simp [hq, this]
    · by_cases hqr : q = r
      · subst hqr; simp [hq]
      · simp [hq, hqr, Ne.symm hqr]) hI

/-- `CallPost.keeps_dropStorage_of` for a sequential call's observation
as events. -/
theorem SCallPost.keeps_dropStorage_of {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {io : ICallObs} {R : Nat → Prop} (hR : ∀ q, R q → 0 < F.ext q) (hentry : EntryOK A F G args V rd)
    (h : SCallPost E G P args V rd io (.ok (r, V', rd'))) (hS : DropStorage V R) : DropStorage V' R := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, -, -⟩, hseq, -⟩ := h
  obtain ⟨-, hf, -⟩ := hrun.seqSummary hentry hseq
  intro c hc o' ho' ht
  have hback : Reachable V.heap R c := by
    refine hc.lift (P := fun c => Reachable V.heap R c) (fun q hq => .root hq) fun a o b ha hb ih => ?_
    have hpa : Protected F V.heap a := ih.mono_roots hR
    obtain ⟨o₀, h0, -, -⟩ := SameShape.some (H := s.view.heap) (H' := V.heap) (hf.shape a hpa).symm ha
    exact .edge ih h0 hb
  have hc0 : Protected F V.heap c := hback.mono_roots hR
  obtain ⟨o, ho, hto⟩ := hf.tracked c o' hc0 ho' ht
  have hsh := hf.shape c hc0
  have he := hsh.extent ho ho'
  have hb : o'.2 = o.2 := by
    unfold SameShape at hsh; rw [ho, ho'] at hsh
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    exact hsh.2.2.symm
  obtain ⟨hab, hpk⟩ := hS c hback o ho hto
  exact ⟨hab.transfer hb he fun n hn => hf.blocks c n hc0 hn, hpk⟩

/-- `CallPost.entryOK_result_of` for a sequential call's observation as
events. -/
theorem SCallPost.entryOK_result_of {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hentry : EntryOK A F G args V rd) (hsub : ∀ g, G' g → G g)
    (h : SCallPost E G' P args V rd io (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  have hE' : EntryOK A F G' args V rd := hentry.restrictGlobals hsub
  refine CallInv.widenGlobals (SCallPost.entryOK_result hE' h) hentry.globals ?_
  exact SCallPost.keeps_dropStorage_of hentry.globals hE' h fun c hc =>
    hentry.storage c (hc.mono_roots fun _ hq => .inr hq)

/-- The blocks the operations among the events `evs` from `s` are
granted, in order (`CallState.grants` for events). -/
def CallEvent.grants : CallState → List CallEvent → List (Nat × Nat)
  | _, [] => []
  | s, .own t :: evs => s.grant t ++ CallEvent.grants t evs
  | s, e :: evs => CallEvent.grants (e.next s) evs

/-- The events' grants are the observation's. -/
theorem CallEvent.grants_own (s : CallState) (tr : List CallState) :
    CallEvent.grants s (tr.map .own) = s.grants tr := by
  induction tr generalizing s with
  | nil => rfl
  | cons t tr ih => simp only [List.map_cons, CallEvent.grants, CallState.grants, ih]

/-- Every block granted along a run among other threads' changes is a
packable, positive request mimalloc may grant, of fresh storage
(`LegalRun.grants_ok`). -/
theorem IRun.grants_ok {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState}
    {evs : List CallEvent} (h : IRun E G s evs t) :
    ∀ b ∈ CallEvent.grants s evs,
      Packable b.1 ∧ 0 < b.2 ∧ b.1 + b.2 ≤ A.top ∧ b.2 ≤ mallocMax ∧ E.Fresh b.1 b.2 := by
  induction h with
  | nil => intro b hb; simp [CallEvent.grants] at hb
  | own hs _ ih =>
    intro b hb
    simp only [CallEvent.grants, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hs.grant_alloc b hb
    · exact ih b hb
  | env _ ih => exact ih
  | mark _ _ _ _ _ _ ih => exact ih
  | refSwap _ _ ih => exact ih

/-- `CallPost.requests_ok` for a call's observation as events: each
granted block's request is positive and within the user address space,
and so is an ordinary resource failure's (`outOfMemory`) refused
request. A size rejection's (`sizeRejected`) request is not bounded
here. -/
theorem ICallPost.requests_ok {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {args : List Nat}
    {V : AllocView} {rd : ByteReader} {io : ICallObs} {out : Outcome (Nat × AllocView × ByteReader)}
    (h : ICallPost E G P args V rd io out) :
    (∀ b ∈ CallEvent.grants (CallState.entry args V rd) io.events,
      Packable b.1 ∧ 0 < b.2 ∧ b.1 + b.2 ≤ A.top ∧ b.2 ≤ mallocMax ∧ E.Fresh b.1 b.2) ∧
    ∀ n, io.ending = some (.ordinary (.outOfMemory n)) → 0 < n ∧ n ≤ oomMax A := by
  match out, h with
  | .ok _, ⟨_, hnone, _, hrun, _⟩ =>
    exact ⟨hrun.grants_ok, fun n hn => by rw [hnone] at hn; cases hn⟩
  | .abort, ⟨_, hrun, e, he, hp⟩ =>
    refine ⟨hrun.grants_ok, fun n hn => ?_⟩
    rw [he] at hn; cases hn; exact hp

/-! ## Sequential calls with ref exchanges (REFST-APPLY)

The results above for a sequential call that may exchange references
(`SCallPostX`). They ask nothing of the refs exchanged: an exchange keeps
the invariant (`CallInv.refSwap_inv`), and a drop's storage over the
reach of roots the frame holds (`CallInv.refSwap_storage`). -/

/-- **A step keeping the caller's part keeps a drop's storage over the
reach of roots the frame holds** (`SCallPost.keeps_dropStorage_of`'s
argument, at one step). -/
theorem StepFrame.keeps_dropStorage {F : CallFrame} {s s' : CallState} {R : Nat → Prop}
    (hR : ∀ q, R q → 0 < F.ext q) (hf : StepFrame F s s') (hS : DropStorage s.view R) :
    DropStorage s'.view R := by
  intro c hc o' ho' ht
  have hback : Reachable s.view.heap R c := by
    refine hc.lift (P := fun c => Reachable s.view.heap R c) (fun q hq => .root hq)
      fun a o b ha hb ih => ?_
    have hpa : Protected F s.view.heap a := ih.mono_roots hR
    obtain ⟨o₀, h0, -, -⟩ := SameShape.some (H := s'.view.heap) (H' := s.view.heap) (hf.shape a hpa).symm ha
    exact .edge ih h0 hb
  have hc0 : Protected F s.view.heap c := hback.mono_roots hR
  obtain ⟨o, ho, hto⟩ := hf.tracked c o' hc0 ho' ht
  have hsh := hf.shape c hc0
  have he := hsh.extent ho ho'
  have hb : o'.2 = o.2 := by
    unfold SameShape at hsh; rw [ho, ho'] at hsh
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    exact hsh.2.2.symm
  obtain ⟨hab, hpk⟩ := hS c hback o ho hto
  exact ⟨hab.transfer hb he fun n hn => hf.blocks c n hc0 hn, hpk⟩

/-- **An exchange keeps a drop's storage over the reach of any roots**,
whatever ref it exchanges: a path through the ref's new slot continues
at the new word, which the call held, so its reach was in the call's
storage (`CallInv.storage`); the ref itself keeps its block record and
its kind; nothing else changes. -/
theorem CallInv.refSwap_storage {F : CallFrame} {G : Nat → Prop} {s t : CallState} {k : RefOp}
    {x : Nat} {R : Nat → Prop} (hI : CallInv A F G s) (he : RefSwapEffect A G k s x t)
    (hS : DropStorage s.view R) : DropStorage t.view R := by
  have hU : DropStorage s.view (fun q => R q ∨ (0 < s.held q ∨ G q)) := fun c hc o ho ht => by
    rcases Reachable.or_roots hc with h | h
    · exact hS c h o ho ht
    · exact hI.storage c h o ho ht
  obtain ⟨⟨hdr, body⟩, size, v, v', rd', hx, ha, hb, -, -, hheld, -, -, rfl⟩ := he
  simp only at hb; subst hb
  have hH' : ∀ c, s.view.heap.set x (hdr, .sealed .ref size [v']) c =
      if c = x then some (hdr, .sealed .ref size [v']) else s.view.heap c := fun _ => rfl
  refine hU.transfer (Q := (· = x)) (fun c hc => ?_) (fun c oc hq hoc ht => ?_)
    (fun c oc hoc _ _ hq => ?_) fun c n _ _ hn => hn
  · refine hc.lift (P := fun c => Reachable s.view.heap _ c ∨ c = x) (fun c hc => .inl (.root (.inl hc)))
      fun a' oc b ha' hb hp => ?_
    dsimp only at ha'
    rw [hH'] at ha'
    split at ha'
    · next hea =>
      subst hea; cases ha'
      have := List.count_pos_iff.mpr (show b ∈ (ObjBody.sealed .ref size [v']).refs from hb)
      have := hheld b
      exact .inl (.root (.inr (.inl (by omega))))
    · next hea => exact .inl (.edge (hp.resolve_right hea) ha' hb)
  · subst hq
    dsimp only at hoc
    rw [hH'] at hoc; simp only [ite_true, Option.some.injEq] at hoc; subst hoc
    exact hI.storage c hx _ ha ht
  · dsimp only at hoc
    rw [hH'] at hoc; simp only [hq, ite_false] at hoc
    exact ⟨oc, hoc, ‹_›, rfl, rfl⟩

/-- **A sequential run with ref exchanges keeps the invariant and a
drop's storage over the reach of roots the frame holds**, whatever refs
it exchanges: each operation and mark by the caller's part it keeps at
its state (`StepFrame.keeps_dropStorage`), each exchange by
`CallInv.refSwap_inv` and `CallInv.refSwap_storage`. -/
theorem IRun.keepsStorageX {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {R : Nat → Prop}
    {s₀ s : CallState} {evs : List CallEvent} (hR : ∀ q, R q → 0 < F.ext q)
    (hI : CallInv A F G s₀) (h : IRun E G s₀ evs s) (hs : CallEvent.SeqX s₀ evs)
    (hS : DropStorage s₀.view R) : CallInv A F G s ∧ DropStorage s.view R := by
  induction h with
  | nil => exact ⟨hI, hS⟩
  | own hst _ ih =>
    obtain ⟨hI₂, hf₁⟩ := hst.inv hI
    exact ih hI₂ hs (hf₁.keeps_dropStorage hR hS)
  | env _ _ => exact hs.elim
  | mark _ _ _ _ _ _ ih =>
    obtain ⟨hm, hs'⟩ := hs
    obtain ⟨hI₂, hf₁⟩ := hI.markMt hm
    exact ih hI₂ hs' (hf₁.keeps_dropStorage hR hS)
  | refSwap hsw _ ih => exact ih (hI.refSwap_inv hsw) hs (hI.refSwap_storage hsw hS)

/-- `SCallPost.entryOK_result` with ref exchanges, whatever refs. -/
theorem SCallPostX.entryOK_result {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {io : ICallObs} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, hheld, hraw, hresv⟩, hseq, -⟩ := h
  obtain ⟨hI, -⟩ := hrun.keepsStorageX (R := fun _ => False) (fun _ h => h.elim) hentry hseq
    fun _ hc => by
      exfalso
      induction hc with
      | root h => exact h
      | edge _ _ _ ih => exact ih
  have e : s = ⟨s.view, s.bytes, s.held, s.raw, s.resv⟩ := rfl
  rw [e, hheld, hraw, hresv] at hI
  exact CallInv.of_held (fun q => by
    simp only [argRefs, resultRefs, List.count_singleton]
    by_cases hq : IsScalar q
    · have : ¬ (q = r ∧ ¬ IsScalar r) := fun ⟨e, h⟩ => h (e ▸ hq)
      simp [hq, this]
    · by_cases hqr : q = r
      · subst hqr; simp [hq]
      · simp [hq, hqr, Ne.symm hqr]) hI

/-- `SCallPost.keeps_dropStorage_of` with ref exchanges, whatever refs:
a drop's storage over the reach of roots `R` the frame holds (not all of
the frame's: an object outside the call need not be in a drop's
storage). -/
theorem SCallPostX.keeps_dropStorage_of {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {io : ICallObs} {R : Nat → Prop} (hR : ∀ q, R q → 0 < F.ext q) (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd'))) (hS : DropStorage V R) :
    DropStorage V' R := by
  obtain ⟨⟨-, -, s, hrun, rfl, rfl, -, -⟩, hseq, -⟩ := h
  exact (hrun.keepsStorageX hR hentry hseq hS).2

/-- `SCallPost.keeps_dropStorage` with ref exchanges, whatever refs
(`SCallPostX.keeps_dropStorage_of` at all of the frame's roots). -/
theorem SCallPostX.keeps_dropStorage {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat}
    {io : ICallObs} (hentry : EntryOK A F G args V rd)
    (h : SCallPostX E G P args V rd io (.ok (r, V', rd'))) (hS : DropStorage V (0 < F.ext ·)) :
    DropStorage V' (0 < F.ext ·) :=
  SCallPostX.keeps_dropStorage_of (fun _ h => h) hentry h hS

/-- `SCallPost.entryOK_result_of` with ref exchanges, whatever refs: the
caller's globals widened back over the storage the call keeps on the
callee's. -/
theorem SCallPostX.entryOK_result_of {E : RuntimeEnv A} {G G' : Nat → Prop} {P : CallPolicy}
    {F : CallFrame} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {r : Nat} {io : ICallObs}
    (hentry : EntryOK A F G args V rd) (hsub : ∀ g, G' g → G g)
    (h : SCallPostX E G' P args V rd io (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  have hE' : EntryOK A F G' args V rd := hentry.restrictGlobals hsub
  refine CallInv.widenGlobals (SCallPostX.entryOK_result hE' h) hentry.globals ?_
  exact SCallPostX.keeps_dropStorage_of hentry.globals hE' h fun c hc =>
    hentry.storage c (hc.mono_roots fun _ hq => .inr hq)

end LeanObjectModel
