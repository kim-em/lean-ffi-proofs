/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.MarkSpill

/-!
# Why the general return and contract theorems are weaker (SEQMARK S2)

A code spec whose executions are observed as events (`CodeSpec.Exec`
over `ICallObs`) can mark its argument with `lean_mark_mt`. Two
refutations, on `MarkSpill.lean`'s 17-field constructor, whose marking
makes one 256-byte worklist growth request:

- **The return theorems need their `markFailed` arm.** The spec lists
  the return after the request is granted and the failed mark after it
  is refused. It is legal (`CodeSpec.Legal`), makes progress
  (`CodeSpec.Progress`), its allocator never refuses (`AllocServesE`),
  its failing observation follows it (`ICallObs.Follows`), and the
  entry has room for its bound. Yet one of its executions aborts. So
  `CodeSpec.returns`'s conclusion, a return, does not hold of an
  observation of events. `CodeSpec.returns_events` concludes a return or
  a failed mark. A mark's growth request is a `new char[]`, not a Lean
  allocator request: `AllocServesE` counts it against the bound but does
  not promise it. `new[]`'s premise does (`NewServesE`, with the
  execution following it, `ICallObs.FollowsNew`), and excludes this
  execution (`CodeSpec.returns_served`; `SpillServe.lean`).
- **The contract theorems need `OpsOnly` for a `CallObs`.** The same
  spec's return is a legal outcome, but no observation of operations
  alone (`CallObs`) reaches it under `CallPost`. No operation moves a
  count to the marked `markMtRc 1`: every operation keeps each object's
  count positive in range, or stuck at or below `LEAN_RC_STICKY`
  (`runRcOK`). So `CodeSpec.Legal.callPost`'s conclusion,
  `∃ obs, CallPost …`, fails without `CodeSpec.OpsOnly`, and the spec is
  not `OpsOnly`. `CodeSpec.Legal.callPost_events` concludes
  `∃ io, SCallPost …`.
- **`ApplyAux.toInterleaved` needs `OpsOnly`.** An application of a
  closure of a marking code, legal among other threads, has no
  transcript whose code observation is a `CallObs.toI`
  (`toInterleaved_marking_false`); `Apply.toInterleaved_events` gives
  one with no other threads' step (`ApplyObsI.NoEnvE`).
-/

namespace LeanObjectModelTests.SeqMarkSpec

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
  LeanObjectModelTests.MarkSplit LeanObjectModelTests.MarkSpill

private abbrev A : AddrProfile := .aarch64_va48

private abbrev Q : Nat → Prop := fun _ => False

/-! ## The mark, returning and failing, from one entry -/

/-- `MarkSpill.segmentF` at given bytes. -/
theorem segmentAt {rd rd' : ByteReader} (hV : Vf.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') (hV' : Vf1.WF A rd') :
    MarkSegment A [] Q Q (fun _ => 0) 0x100 [256] (crf (g0 rd)) (crf (gend rd')) := by
  have h01 := walkF (startF hV) rfl (fun r hr _ => by
      simp only [g0, g1, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [g1, r0])
  have h12 := walkF (markF hV hw) rfl (fun r hr _ => by
      simp only [g1, gk, g0, List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [gk, rk, r0])
  have h23 := walkF (finishF hV') rfl (fun r hr _ => by
      simp only [gk, gend, List.append_nil, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [gend])
  obtain ⟨c, p, hsk⟩ := skipsF rd' 17
  refine ⟨GState.callIdle_nil rfl, GState.callIdle_nil rfl, .inr ⟨_, _, _, _, _, _, _, _, h01,
    busy_g1 rd, ⟨r0, List.mem_singleton_self _, rfl, rfl⟩, .own ⟨h12, busy_gk rd' 17⟩ hsk, h23,
    fun r hr _ => ?_⟩⟩
  simp only [crf, gk, List.mem_singleton] at hr
  subst hr
  exact tf1_reqs

/-- The refused request's end is permitted, at given bytes. -/
theorem permittedAt {P : CallPolicy} {rd rd' : ByteReader} (hV : Vf.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') :
    ICallEnd.Permitted A P (csF rd) (.markFailed 0x100 [] 256 Vf1 rd') := by
  have h01 := walkF (startF hV) rfl (fun r hr _ => by
      simp only [g0, g1, List.nil_append, List.mem_singleton] at hr; subst hr
      exact ⟨rfl, fun _ => Nat.le_refl _⟩) (by simp [g1, r0])
  have hS : MarkFailSegment A [] Q Q (fun _ => 0) 0x100 [] 256 (crf (g0 rd)) (gfail rd') :=
    ⟨GState.callIdle_nil rfl, _, _, _, _, _, _, h01, busy_g1 rd, ⟨r0, List.mem_singleton_self _, rfl, rfl⟩,
      .done _, failF hV hw, rfail, List.mem_singleton_self _, rfl, rfl, by decide⟩
  exact hS.permitted (fun _ h => h) (fun _ h h' => absurd h h') (discF rd) (RunState.Laid.of_laid hV.laid) (fun _ h => hV.1.scalar_none h) (atF rd)
    (.inr (show 0 < heldF 0x100 by decide)) preF

/-- The walk fails at its first request. -/
theorem failsF : MarkFails isUnshared markMtRc Vf.heap 0x100 1 tf1 :=
  ⟨MarkWalk.start Vf.heap 0x100, .refl _,
    .mark (x := 0x100) (rest := []) (o := of) rfl (by decide) of_at (by decide), by decide,
    by rw [tf1_reqs]; decide⟩

theorem argRefs_eq : argRefs [0x100] = resultRefs 0x100 := funext fun q => by
  by_cases hq : q = 0x100
  · subst hq; decide
  · simp only [argRefs, resultRefs, hq, false_and, ite_false, List.count_singleton]
    split <;> simp [beq_iff_eq, Ne.symm hq]

/-- The observation of the mark that returns. -/
def obsRet (rd' : ByteReader) : ICallObs := ⟨[.mark 0x100 [256] Vf1 rd'], none⟩

/-- The observation of the mark whose request is refused. -/
def obsFail (rd' : ByteReader) : ICallObs := ⟨[], some (.markFailed 0x100 [] 256 Vf1 rd')⟩

/-- **The mark that returns is a sequential call.** -/
theorem sCallPost_ret {E : RuntimeEnv A} {P : CallPolicy} {rd rd' : ByteReader} (hV : Vf.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') (hV' : Vf1.WF A rd') :
    SCallPost E (fun _ => False) P [0x100] Vf rd (obsRet rd') (.ok (0x100, Vf1, rd')) := by
  have hI : IRun E (fun _ => False) (csF rd) [.mark 0x100 [256] Vf1 rd'] ((csF rd).withView Vf1 rd') :=
    (segmentAt hV hw hV').iRun (fun _ h => h) (fun _ h h' => absurd h h') (discF rd) (RunState.Laid.of_laid hV.laid)
      (fun _ h => hV.1.scalar_none h) (atF rd) (.inr (show 0 < heldF 0x100 by decide)) preF (.nil _)
  cases hI with
  | mark _ hlt hpre hsame hret _ =>
    exact ⟨⟨by decide, rfl, _,
      .mark (.inr (show 0 < argRefs [0x100] 0x100 by decide)) hlt hpre hsame hret (.nil _), rfl, rfl,
      argRefs_eq, rfl, rfl⟩, ⟨⟨[0x100], markSetF, hw⟩, trivial⟩, fun e he => by cases he⟩

/-- **The mark whose request is refused is a sequential call.** -/
theorem sCallPost_fail {E : RuntimeEnv A} {P : CallPolicy} {rd rd' : ByteReader} (hV : Vf.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') :
    SCallPost E (fun _ => False) P [0x100] Vf rd (obsFail rd') .abort := by
  obtain ⟨-, h1, h2, h3⟩ := permittedAt (P := P) hV hw
  exact ⟨⟨_, .nil _, _, rfl, .inr (show 0 < argRefs [0x100] 0x100 by decide), h1, h2, h3⟩, trivial,
    fun e he => by cases he; exact ⟨tf1, failsF, by rw [tf1_done]; exact hw⟩⟩

/-! ## The spec -/

/-- A call that marks its argument: it returns it after the growth
request is granted, and fails the mark after it is refused. Its bound
is the request. -/
def markSpec (rd' : ByteReader) : CodeSpec where
  Pre _ _ _ := True
  Exec _ _ _ io out :=
    (io = obsRet rd' ∧ out = .ok (0x100, Vf1, rd')) ∨ (io = obsFail rd' ∧ out = .abort)
  bound _ _ := 256

theorem markSpec_legal {E : RuntimeEnv A} {rd rd' : ByteReader} (hV : Vf.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') (hV' : Vf1.WF A rd') :
    (markSpec rd').Legal E [0x100] Vf rd := by
  rintro io out (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨sCallPost_ret hV hw hV', Nat.le_of_eq (by rfl)⟩
  · exact ⟨sCallPost_fail hV hw, Nat.le_of_eq (by rfl)⟩

theorem markSpec_progress (rd rd' : ByteReader) : (markSpec rd').Progress A [0x100] Vf rd :=
  ⟨⟨_, _, .inl ⟨rfl, rfl⟩⟩, fun io h => by
    rcases h with ⟨-, h⟩ | ⟨rfl, -⟩
    · cases h
    · exact ⟨_, rfl, trivial⟩,
   fun _ => ⟨_, _, _, _, .inl ⟨rfl, rfl⟩⟩⟩

/-- An allocator that refuses no request. -/
def neverRefuse : AllocRel := fun _ _ r => r.isSome = true

theorem allocServesE_never (s : CallState) (G : Nat → Prop) (B : Nat) :
    AllocServesE A s G B neverRefuse :=
  fun _ _ _ _ _ _ _ h => Bool.false_ne_true h

theorem follows_fail (rd rd' : ByteReader) :
    (obsFail rd').Follows (CallState.entry [0x100] Vf rd) neverRefuse :=
  ⟨trivial, fun _ h => by cases h⟩

/-- The entry has room for the bound. -/
theorem roomF : Vf.Room A 256 := by
  refine .inr ⟨0x1000, by decide, fun q _ h => show q < 2 ^ 48 by omega,
    ⟨by decide, show 0x1000 + 256 ≤ 2 ^ 48 by decide, by decide, fun a o ho => ?_,
      fun b hb => by simp [Vf, AllocView.ofHeap] at hb, fun b hb => by simp [Vf, AllocView.ofHeap] at hb⟩⟩
  have h1 := mem_of_lookup (l := MarkSpill.lf) ho
  simp only [MarkSpill.lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact .inr (by decide)

/-! ## The return theorems need their `markFailed` arm -/

/-- **A legal, progressing spec, its allocator serving, its observation
following it and its entry with room, has an execution that aborts**:
at the failed mark. -/
theorem markSpec_aborts {E : RuntimeEnv A} : ∃ rd rd',
    (markSpec rd').Legal E [0x100] Vf rd ∧ (markSpec rd').Progress A [0x100] Vf rd ∧
    (markSpec rd').Exec [0x100] Vf rd (obsFail rd') .abort ∧
    AllocServesE A (CallState.entry [0x100] Vf rd) (markSpec rd').globals
      ((markSpec rd').bound [0x100] Vf.heap) neverRefuse ∧
    (obsFail rd').Follows (CallState.entry [0x100] Vf rd) neverRefuse ∧
    Vf.Room A ((markSpec rd').bound [0x100] Vf.heap) := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  exact ⟨rd, rd', markSpec_legal hV hw hV', markSpec_progress rd rd', .inr ⟨rfl, rfl⟩,
    allocServesE_never _ _ _, follows_fail rd rd', roomF⟩

/-- **`CodeSpec.returns`'s conclusion, over an observation of events,
is false**: under `returns_events`'s premises (`AllocServesE`, the
observation following the allocator, room for the bound), an
execution need not return. -/
example : ¬ ∀ (spec : CodeSpec) (args : List Nat) (V : AllocView) (rd : ByteReader) (io : ICallObs)
    (out : Outcome (Nat × AllocView × ByteReader)) (M : AllocRel),
    spec.Legal (.anyRoom A) args V rd → spec.Progress A args V rd → spec.Exec args V rd io out →
    AllocServesE A (CallState.entry args V rd) spec.globals (spec.bound args V.heap) M →
    io.Follows (CallState.entry args V rd) M → V.Room A (spec.bound args V.heap) →
    ∃ r V' rd', out = .ok (r, V', rd') := fun h => by
  obtain ⟨rd, rd', hL, hP, hx, hA, hF, hR⟩ := markSpec_aborts (E := .anyRoom A)
  obtain ⟨_, _, _, h⟩ := h _ _ _ _ _ _ _ hL hP hx hA hF hR
  cases h

/-- `CodeSpec.returns_events` takes the failed mark's arm here. -/
example {E : RuntimeEnv A} : ∃ rd' : ByteReader, ∃ (w : Nat) (prior : List Nat) (n : Nat)
    (V' : AllocView) (rd'' : ByteReader), (obsFail rd').ending = some (.markFailed w prior n V' rd'') := by
  obtain ⟨rd, rd', hL, hP, hx, hA, hF, hR⟩ := markSpec_aborts (E := E)
  rcases CodeSpec.returns_events hL hP hx hA hF hR with ⟨_, _, _, h, -⟩ | h
  · cases h
  · exact ⟨rd', h⟩

/-! ## The contract theorems need `OpsOnly` for a `CallObs`

No operation (`CallStep`) moves a count to `markMtRc 1 = -1`: each
keeps every count positive within `INT_MAX`, or stuck at or below
`LEAN_RC_STICKY`. -/

/-- A count positive within `INT_MAX`, or stuck. -/
def RcOK (rc : Int) : Prop := (0 < rc ∧ rc ≤ Layout.intMax) ∨ rc ≤ Layout.rcSticky

theorem rcOK_incRefN {rc : Int} (n : Nat) (h : RcOK rc) : RcOK (incRefN rc n) := by
  unfold RcOK at *
  rcases h with ⟨h0, h1⟩ | h
  · by_cases hn : n > Layout.rcIncMax
    · simp only [incRefN, hn, ite_true, incRefHugeN, h0]
      split
      · exact .inr (by decide)
      · simp only [Layout.intMax] at *; omega
    · simp only [incRefN, hn, ite_false, h0, ite_true, wrap32]
      simp only [Layout.rcIncMax, Layout.intMax, Layout.rcSticky, Layout.intMin] at *
      omega
  · have hu : ¬ isUnstuckMt rc = true := by
      simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq]; omega
    have h0 : ¬ 0 < rc := by simp only [Layout.rcSticky, Layout.intMin] at h; omega
    by_cases hn : n > Layout.rcIncMax
    · simp only [incRefN, hn, ite_true, incRefHugeN, h0, ite_false, incRefHugeMt_of_not hu]
      exact .inr h
    · simp only [incRefN, hn, ite_false, h0, hu]
      exact .inr h

theorem rcOK_decRef {rc r : Int} (h : RcOK rc) (hd : decRef rc = some r) : RcOK r := by
  unfold RcOK at *
  rcases h with ⟨h0, h1⟩ | h
  · by_cases hlt : 1 < rc
    · simp only [decRef, hlt, ite_true, Option.some.injEq] at hd
      subst hd; exact .inl ⟨by omega, by omega⟩
    · have e : rc = 1 := by omega
      subst e; simp [decRef, decRefCold] at hd
  · have hs : rc ≤ Layout.rcStickyDrop := by
      simp only [Layout.rcSticky, Layout.rcStickyDrop, Layout.intMin] at *; omega
    have e : decRef rc = some rc := by
      have h1 : ¬ 1 < rc := by simp only [Layout.rcSticky, Layout.intMin] at h; omega
      have h2 : rc ≠ 0 := by simp only [Layout.rcSticky, Layout.intMin] at h; omega
      have h3 : rc ≠ 1 := by simp only [Layout.rcSticky, Layout.intMin] at h; omega
      simp [decRef, decRefCold, h1, h2, h3, hs]
    rw [e] at hd; cases hd; exact .inr h

theorem rcOK_decN {rc : Int} (h : RcOK rc) : ∀ {k : Nat} {r : Int}, decN rc k = some r → RcOK r
  | 0, _, hd => by cases hd; exact h
  | k + 1, r, hd => by
    simp only [decN] at hd
    cases e : decN rc k with
    | none => rw [e] at hd; cases hd
    | some r' => rw [e] at hd; exact rcOK_decRef (rcOK_decN h e) hd

/-- Every object's count is `RcOK`. -/
def HeapRcOK (H : LeanHeap) : Prop := ∀ a o, H a = some o → RcOK o.1.rc

theorem HeapRcOK.setRc {H : LeanHeap} {a : Nat} {r : Int} (h : HeapRcOK H) (hr : RcOK r) :
    HeapRcOK (H.setRc a r) := fun b o hb => by
  unfold LeanHeap.setRc at hb
  split at hb
  · simp only [Option.map_eq_some_iff] at hb
    obtain ⟨_, -, rfl⟩ := hb
    exact hr
  · exact h b o hb

theorem HeapRcOK.set {H : LeanHeap} {a : Nat} {o : Obj} (h : HeapRcOK H) (hr : RcOK o.1.rc) :
    HeapRcOK (H.set a o) := fun b o' hb => by
  unfold LeanHeap.set at hb
  split at hb
  · cases hb; exact hr
  · exact h b o' hb

theorem HeapRcOK.erase {H : LeanHeap} {a : Nat} (h : HeapRcOK H) : HeapRcOK (H.erase a) := fun b o hb => by
  unfold LeanHeap.erase at hb
  split at hb
  · cases hb
  · exact h b o hb

theorem rcOK_one : RcOK 1 := .inl ⟨by decide, by decide⟩

theorem heapRcOK_decRef {a : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (h : DecRef a V rd (.ok (V', rd'))) (hs : HeapRcOK V.heap) : HeapRcOK V'.heap := by
  obtain ⟨o, ho, h⟩ := h
  revert h
  cases hd : decRef o.1.rc with
  | some rc' =>
    intro h
    simp only at h
    split at h
    · rw [h.1]; exact hs
    · obtain ⟨_, -, rfl, -⟩ := h
      exact hs.setRc (rcOK_decRef (hs _ _ ho) hd)
  | none =>
    intro h
    simp only at h
    obtain ⟨F, H', hD, rfl, -⟩ := h
    intro c o' hc
    change H' c = some o' at hc
    by_cases hF : c ∈ F
    · rw [hD.freed c hF] at hc; cases hc
    · cases hH : V.heap c with
      | none => rw [hD.absent c hH] at hc; cases hc
      | some o₀ =>
        obtain ⟨rc', hrc, he⟩ := hD.survivors c o₀ hH hF
        rw [he] at hc; cases hc
        exact rcOK_decN (hs _ _ hH) hrc

theorem CallStep.heapRcOK {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState} (h : CallStep E G s t)
    (hs : HeapRcOK s.view.heap) : HeapRcOK t.view.heap := by
  cases h with
  | retain _ _ hinc =>
    obtain ⟨o, ho, rfl, -⟩ := hinc
    exact hs.setRc (rcOK_incRefN _ (hs _ _ ho))
  | drop _ _ hd => exact heapRcOK_decRef hd hs
  | alloc _ _ _ ha =>
    obtain ⟨-, -, -, -, rfl, -⟩ := ha
    exact hs
  | init => exact hs
  | publish _ _ h1 =>
    intro b o hb
    simp only [AllocView.publish] at hb
    split at hb
    · cases hb; rw [h1]; exact rcOK_one
    · exact hs b o hb
  | write _ _ _ h1 =>
    exact hs.set (by rw [h1]; exact rcOK_one)
  | free _ _ _ _ hf =>
    obtain ⟨_, _, -, -, rfl, -⟩ := hf
    exact hs.erase
  | freeRaw => exact hs
  | reserve hr =>
    obtain ⟨-, -, -, -, rfl, -⟩ := hr
    exact hs
  | freeReserved => exact hs

/-- **No run of operations moves a count out of `RcOK`.** -/
theorem runRcOK {E : RuntimeEnv A} {G : Nat → Prop} {s t : CallState} {tr : List CallState}
    (h : LegalRun E G s tr t) (hs : HeapRcOK s.view.heap) : HeapRcOK t.view.heap := by
  induction h with
  | refl => exact hs
  | step hst _ ih => exact ih (CallStep.heapRcOK hst hs)

theorem heapRcOK_Vf : HeapRcOK Vf.heap := fun a o ho => by
  have h1 := mem_of_lookup (l := MarkSpill.lf) ho
  simp only [MarkSpill.lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  exact rcOK_one

/-- **No observation of operations alone reaches the marked root.** -/
theorem no_callPost {E : RuntimeEnv A} {G : Nat → Prop} {P : CallPolicy} {rd rd' : ByteReader} :
    ¬ ∃ obs, CallPost E G P [0x100] Vf rd obs (.ok (0x100, Vf1, rd')) := by
  rintro ⟨obs, -, -, s, hr, hv, -⟩
  have h := runRcOK hr heapRcOK_Vf
  rw [hv] at h
  exact absurd (h 0x100 ofm (by decide)) (by unfold RcOK; decide)

/-- **A legal spec's return that no `CallObs` reaches under `CallPost`.** -/
theorem markSpec_no_callPost {E : RuntimeEnv A} : ∃ rd rd',
    (markSpec rd').Legal E [0x100] Vf rd ∧ (markSpec rd').Post [0x100] Vf rd (.ok (0x100, Vf1, rd')) ∧
    ¬ ∃ obs, CallPost E (markSpec rd').globals (markSpec rd').policy [0x100] Vf rd obs
      (.ok (0x100, Vf1, rd')) := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  exact ⟨rd, rd', markSpec_legal hV hw hV', ⟨_, .inl ⟨rfl, rfl⟩⟩, no_callPost⟩

/-- **`CodeSpec.Legal.callPost`'s conclusion, without `OpsOnly`, is
false.** -/
example : ¬ ∀ (spec : CodeSpec) (args : List Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)),
    spec.Legal (.anyRoom A) args V rd → spec.Post args V rd out →
    ∃ obs, CallPost (.anyRoom A) spec.globals spec.policy args V rd obs out := fun h => by
  obtain ⟨rd, rd', hL, hP, hno⟩ := markSpec_no_callPost (E := .anyRoom A)
  exact hno (h _ _ _ _ _ hL hP)

/-- The spec is not `OpsOnly` (so `CodeSpec.Legal.callPost` does not
apply), and `CodeSpec.Legal.callPost_events` gives its return as a
sequential call. -/
example {E : RuntimeEnv A} : ∃ rd rd', ¬ (markSpec rd').OpsOnly ∧
    ∃ io, SCallPost E (markSpec rd').globals (markSpec rd').policy [0x100] Vf rd io
      (.ok (0x100, Vf1, rd')) := by
  obtain ⟨rd, rd', hL, hP, hno⟩ := markSpec_no_callPost (E := E)
  exact ⟨rd, rd', fun hops => hno (hL.callPost hP hops), hL.callPost_events hP⟩


/-! ## `ApplyAux.toInterleaved` needs `OpsOnly`

`lean_apply_1(cF, 0x100)` of an exclusive closure `cF` (`0xC0`) of the
marking code, from `Vf` with `cF` beside it: the release frees `cF`,
leaving `Vf`, where the code marks `0x100`. Its observation has a mark
event, so it is no `CallObs.toI`, and no transcript of the application
is `ApplyObsI.NoEnv`. `ApplyAux.toInterleaved_events` gives one that is
`ApplyObsI.NoEnvE`. -/

/-- The marking code at the entry the application reaches, and no other. -/
def mSpec (rd rd' : ByteReader) : CodeSpec :=
  { markSpec rd' with Pre := fun xs V rd₀ => xs = [0x100] ∧ V = Vf ∧ rd₀ = rd }

def mSpecs (rd rd' : ByteReader) : CodeSpecs := fun fn => if fn = 0x9000 then some (mSpec rd rd') else none

def cF : Obj := (⟨1, 0, 0, Layout.tagClosure⟩, .closure 0x9000 1 [])

/-- `Vf` with `cF` beside it, allocator-backed. -/
def Vc : AllocView := ⟨.ofList ((0xC0, cF) :: MarkSpill.lf), [], [(0xC0, 24)]⟩

theorem Vc_free : Vc.freeObj 0xC0 = Vf := by
  have hH : Vc.heap.erase 0xC0 = Vf.heap := funext fun q => by
    by_cases hq : q = 0xC0
    · subst hq; simp only [LeanHeap.erase, ↓reduceIte]; rfl
    · have hb : (q == 0xC0) = false := by simpa using hq
      simp only [LeanHeap.erase, hq, ↓reduceIte, Vc, Vf, AllocView.ofHeap, LeanHeap.ofList, List.lookup, hb]
  simp only [AllocView.freeObj, hH]
  rfl

theorem mLegal {E : RuntimeEnv A} {rd rd' : ByteReader} (hV : Vf.WF A rd)
    (hw : MarkWrites [0x100] markMtRc Vf rd Vf1 rd') (hV' : Vf1.WF A rd') :
    ∀ fn spec, mSpecs rd rd' fn = some spec → ∀ xs V rd₀, spec.Pre xs V rd₀ → spec.LegalI E xs V rd₀ := by
  intro fn spec hS xs V rd₀ hpre
  simp only [mSpecs] at hS
  split at hS
  · cases hS
    obtain ⟨rfl, rfl, rfl⟩ := hpre
    exact CodeSpec.Legal.legalI (fun _ _ _ _ _ => Iff.rfl) (markSpec_legal hV hw hV')
  · cases hS

theorem mApply {E : RuntimeEnv A} (rd rd' : ByteReader) :
    Apply (mSpecs rd rd') E 0xC0 [0x100] Vc rd (.ok (0x100, Vf1, rd')) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux, List.length_cons, List.length_nil]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  refine ⟨cF.1, 0x9000, 1, [], rfl, ?_⟩
  refine ⟨mSpec rd rd', rfl, Vf, rd, ?_, ⟨rfl, rfl, rfl⟩, obsRet rd', .inl ⟨rfl, rfl⟩⟩
  refine ⟨cF.1, 0x9000, 1, [], rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show cF.1.rc = 1 from rfl))]
  exact ⟨_, 24, rfl, by simp [Vc], Vc_free.symm, fun _ _ => rfl⟩

/-- An observation with a mark event, or a failed mark's end, is no
`CallObs`'s. -/
theorem not_toI {rd' : ByteReader} {io : ICallObs} (h : io = obsRet rd' ∨ io = obsFail rd')
    (obs : CallObs) : io ≠ obs.toI := by
  rintro rfl
  rcases h with h | h
  · have := congrArg ICallObs.events h
    simp only [obsRet, CallObs.toI] at this
    cases e : obs.states with
    | nil => rw [e] at this; cases this
    | cons t ts => rw [e] at this; cases this
  · have := congrArg ICallObs.ending h
    simp only [obsFail, CallObs.toI] at this
    cases e : obs.ending with
    | none => rw [e] at this; cases this
    | some _ => rw [e] at this; cases this

/-- The code's observation in any transcript of `mApply`'s application
is the marking code's. -/
theorem mCode {rd rd' : ByteReader} {d : ApplyTarget} {xs : List Nat} {s : ApplySnap} {io : ICallObs}
    {out : Outcome (Nat × AllocView × ByteReader)} (h : ApplyCodeI (mSpecs rd rd') d xs s io out) :
    io = obsRet rd' ∨ io = obsFail rd' := by
  obtain ⟨spec, hS, -, hx⟩ := h
  simp only [mSpecs] at hS
  split at hS
  · cases hS
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  · cases hS

/-- **No transcript of the application is `ApplyObsI.NoEnv`**: its
code's observation is the marking one. -/
theorem not_noEnv {E : RuntimeEnv A} {rd rd' : ByteReader} {fuel : Nat} {obs : ApplyObsI Unit}
    {out : Outcome (Nat × AllocView × ByteReader)}
    (hA : ApplyAuxI (mSpecs rd rd') (ApplyPhaseB E) fuel 0xC0 [0x100] (Vc, rd) obs out) : ¬ obs.NoEnv := by
  intro hne
  cases hA with
  | scalar hs => exact absurd hs (by decide)
  | under _ hh hc =>
    rw [hne.1] at hh
    simp only [ApplyGap.endAt, Vc, cF, LeanHeap.ofList, List.lookup, beq_self_eq_true,
      Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at hh
    obtain ⟨-, -, h2, h3⟩ := hh
    rw [← h2, ← h3] at hc; cases hc
  | underAbort _ hh hc =>
    rw [show _ = [] from hne] at hh
    simp only [ApplyGap.endAt, Vc, cF, LeanHeap.ofList, List.lookup, beq_self_eq_true,
      Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at hh
    obtain ⟨-, -, h2, h3⟩ := hh
    rw [← h2, ← h3] at hc; cases hc
  | exact _ _ _ _ hc => obtain ⟨-, -, -, o, ho⟩ := hne; exact not_toI (mCode hc) o ho
  | exactAbort _ _ _ _ hc => obtain ⟨-, -, o, ho⟩ := hne; exact not_toI (mCode hc) o ho
  | over _ _ _ _ hc => obtain ⟨-, -, -, ⟨o, ho⟩, -⟩ := hne; exact not_toI (mCode hc) o ho
  | overAbort _ _ _ _ hc => obtain ⟨-, -, o, ho⟩ := hne; exact not_toI (mCode hc) o ho

/-- **`ApplyAux.toInterleaved`'s conclusion, without `OpsOnly`, is
false** (here `Apply.toInterleaved`'s): the codes legal among other
threads, an application with no transcript that is `ApplyObsI.NoEnv`. -/
theorem toInterleaved_marking_false : ¬ ∀ (S : CodeSpecs) (E : RuntimeEnv A),
    (∀ fn spec, S fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd) →
    ∀ (f : Nat) (args : List Nat) (V : AllocView) (rd : ByteReader)
      (out : Outcome (Nat × AllocView × ByteReader)),
      Apply S E f args V rd out →
      ∃ obs : ApplyObsI Unit, obs.NoEnv ∧ ApplyI S (ApplyPhaseB E) f args (V, rd) obs out := by
  intro h
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  obtain ⟨obs, hne, -, hA⟩ := h _ (.anyRoom A) (mLegal hV hw hV') _ _ _ _ _ (mApply rd rd')
  exact not_noEnv hA hne

/-- The same for `ApplyAux.toInterleaved`. -/
example : ¬ ∀ (S : CodeSpecs) (E : RuntimeEnv A),
    (∀ fn spec, S fn = some spec → ∀ xs V rd, spec.Pre xs V rd → spec.LegalI E xs V rd) →
    ∀ (fuel f : Nat) (args : List Nat) (V : AllocView) (rd : ByteReader)
      (out : Outcome (Nat × AllocView × ByteReader)),
      ApplyAux S E fuel f args V rd out →
      ∃ obs : ApplyObsI Unit, obs.NoEnv ∧ ApplyAuxI S (ApplyPhaseB E) fuel f args (V, rd) obs out := by
  intro h
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  obtain ⟨obs, hne, hA⟩ := h _ (.anyRoom A) (mLegal hV hw hV') _ _ _ _ _ _ (mApply rd rd').2
  exact not_noEnv hA hne

/-- `Apply.toInterleaved_events` gives the application a transcript with
no other threads' step (`ApplyObsI.NoEnvE`), which is not `NoEnv`. -/
example {E : RuntimeEnv A} : ∃ rd rd', ∃ obs : ApplyObsI Unit, obs.NoEnvE ∧ ¬ obs.NoEnv ∧
    ApplyI (mSpecs rd rd') (ApplyPhaseB E) 0xC0 [0x100] (Vc, rd) obs (.ok (0x100, Vf1, rd')) := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  obtain ⟨obs, hne, hA⟩ := Apply.toInterleaved_events (mLegal (E := E) hV hw hV') (mApply rd rd')
  exact ⟨rd, rd', obs, hne, not_noEnv hA.2, hA⟩

end LeanObjectModelTests.SeqMarkSpec
