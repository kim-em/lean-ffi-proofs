/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.SeqMarkSpec
import LeanObjectModelTests.RelyAccess

/-!
# The C++ allocator premise (SPILLSERVE)

`CodeSpec.returns_events` concludes a return or a failed mark: a mark's
worklist growth is `new[]`'s, which the Lean allocator premise
(`AllocServesE`) does not promise. `NewServesE` is `new[]`'s premise,
and `ICallObs.FollowsNew` the execution's following it; under both,
`CodeSpec.returns_served` gives the return. On `SeqMarkSpec.markSpec`
(`MarkSpill.lean`'s 17-field constructor, one 256-byte growth request)
and `MarkSpill.lean`'s second fixture (two requests, 256 then 512):

- **Positive:** with a `new[]` that never refuses, the premise holds,
  and the spec's executions following it return; the failing one does
  not follow it.
- **Each new premise is needed:** without `FollowsNew` (a never-refusing
  relation) or without `NewServesE` (a refuse-all relation, which the
  failing execution follows) `markSpec_aborts`'s execution aborts; the
  refuse-all relation is not `NewServesE` at the spec's bound 256.
- **The mark's earlier requests are counted:** a relation refusing the
  second request (after 256, of 512) serves at 600 but not at 768; the
  failing observation asks for 768, so no spec listing it is legal at
  600.
- **The combined budget is strictly weaker than one of `new[]`'s
  requests alone** (`NewServesE.of_markReqs`): after a 248-byte Lean
  allocation, a relation refusing the 256-byte growth serves at 256
  counting both, not counting the growth alone.
- **A completed mark's requests are counted:** a relation refusing
  every request after a spilling mark serves at 511 (with a budget
  calculation on the reachable completed mark).
- **The budget is the call's, not a root's:** on two 17-field roots,
  after the first's spilling mark (256 granted), the same relation
  does not serve at 512, the second root's 256-byte request reaching
  the combined demand exactly (`not_newServesE_afterSpill_512`).
- **Index alignment:** each mark's requests are granted after the
  events before it, the failed mark's after all of them
  (`NewRel.grants_iff`), on two marks in sequence.
- **Reachability:** a relation that refuses only after a grant the Lean
  allocator never makes, or only after a request it never granted,
  serves; the forms without those antecedents do not.
- **S2's D is strict:** a Lean allocator refusing an 8-byte request
  after `markSpec`'s mark serves at 8 counting the mark's request
  (`AllocServesE`), not counting grants alone.
- **The prefixes admit the call's own ref exchanges** (`CallEvent.SeqX`):
  after an exchange of a multi-threaded ref's word, the premise serves a
  17-field root's 256-byte growth request (`newServesE_swap`); the
  prefix is not `CallEvent.Seq`, and a relation that may refuse after any
  exchange meets the premise read over `Seq` everywhere
  (`seq_form_afterSwap`), not `NewServesE` (`not_newServesE_afterSwap`).
- `align8` is the identity on a walk's requests, and an observation of
  operations follows any `new[]`.
-/

namespace LeanObjectModelTests.SpillServe

open LeanObjectModel LeanObjectModelTests.GlobalInv LeanObjectModelTests.Mark
  LeanObjectModelTests.MarkSplit LeanObjectModelTests.MarkSpill LeanObjectModelTests.SeqMarkSpec

private abbrev A : AddrProfile := .aarch64_va48

private abbrev Q : Nat → Prop := fun _ => False

/-- The entry of the marking call from `Vf`. -/
abbrev s₀ (rd : ByteReader) : CallState := CallState.entry [0x100] Vf rd

/-- The entry of the two-request marking call from `Vf2`. -/
abbrev s₂ (rd : ByteReader) : CallState := CallState.entry [0x100] Vf2 rd

theorem held₀ : 0 < argRefs [0x100] 0x100 := by decide

/-! ## Relations -/

/-- A `new[]` that grants every request. -/
def neverRefuseNew : NewRel := fun _ _ _ b => b = true

/-- A `new[]` that refuses every request (and may grant it). -/
def refuseAllNew : NewRel := fun _ _ _ _ => True

theorem newServesE_never (s : CallState) (G : Nat → Prop) (B : Nat) (M : AllocRel) :
    NewServesE A s G B M neverRefuseNew :=
  fun _ _ _ _ _ _ _ _ _ h => Bool.false_ne_true h

/-- Every run is reachable under the never-refusing Lean allocator. -/
theorem reaches_never : ∀ (s : CallState) (pre tr : List CallState), neverRefuse.Reaches s pre tr
  | _, _, [] => trivial
  | _, _, _ :: tr => ⟨fun _ _ => rfl, fun _ _ => rfl, reaches_never _ _ tr⟩

/-! ## The positive case -/

theorem followsNew_ret (rd' : ByteReader) : (obsRet rd').FollowsNew neverRefuseNew :=
  ⟨⟨⟨rfl, trivial⟩, trivial⟩, fun _ _ _ _ _ h => by cases h⟩

/-- **The failing execution does not follow a `new[]` that never
refuses**: `FollowsNew` excludes exactly the S2 counterexample's
execution. -/
theorem not_followsNew_fail (rd' : ByteReader) : ¬ (obsFail rd').FollowsNew neverRefuseNew :=
  fun h => Bool.false_ne_true (h.2 _ _ _ _ _ rfl).2

theorem follows_ret (rd rd' : ByteReader) : (obsRet rd').Follows (s₀ rd) neverRefuse :=
  ⟨reaches_never _ _ _, fun _ h => by cases h⟩

/-- **`markSpec` returns under both premises**: each of its executions
that follows a never-refusing `new[]` returns (`CodeSpec.returns_served`). -/
theorem markSpec_returns_served {E : RuntimeEnv A} : ∃ rd rd',
    ∀ io out, (markSpec rd').Exec [0x100] Vf rd io out → io.FollowsNew neverRefuseNew →
      ∃ r V' rd'', out = .ok (r, V', rd'') ∧
        SCallPost E (markSpec rd').globals (markSpec rd').policy [0x100] Vf rd io (.ok (r, V', rd'')) := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  refine ⟨rd, rd', fun io out hx hFN => ?_⟩
  have hF : io.Follows (s₀ rd) neverRefuse := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact follows_ret rd rd'
    · exact follows_fail rd rd'
  exact CodeSpec.returns_served (markSpec_legal hV hw hV') (markSpec_progress rd rd') hx
    (allocServesE_never _ _ _) hF roomF (newServesE_never _ _ _ _) hFN

/-- The return of `obsRet` in particular, its observation the
sequential contract's. -/
example {E : RuntimeEnv A} : ∃ rd rd', ∃ r V' rd'',
    SCallPost E (markSpec rd').globals (markSpec rd').policy [0x100] Vf rd (obsRet rd') (.ok (r, V', rd'')) := by
  obtain ⟨rd, rd', h⟩ := markSpec_returns_served (E := E)
  obtain ⟨r, V', rd'', -, hcp⟩ := h _ _ (.inl ⟨rfl, rfl⟩) (followsNew_ret rd')
  exact ⟨rd, rd', r, V', rd'', hcp⟩

/-! ## Each new premise is needed -/

/-- **Without `FollowsNew` the return is false**: `markSpec_aborts`'s
execution, under `NewServesE` of a `new[]` that never refuses. -/
example : ¬ ∀ (spec : CodeSpec) (args : List Nat) (V : AllocView) (rd : ByteReader) (io : ICallObs)
    (out : Outcome (Nat × AllocView × ByteReader)) (M : AllocRel) (N : NewRel),
    spec.Legal (.anyRoom A) args V rd → spec.Progress A args V rd → spec.Exec args V rd io out →
    AllocServesE A (CallState.entry args V rd) spec.globals (spec.bound args V.heap) M →
    io.Follows (CallState.entry args V rd) M → V.Room A (spec.bound args V.heap) →
    NewServesE A (CallState.entry args V rd) spec.globals (spec.bound args V.heap) M N →
    ∃ r V' rd', out = .ok (r, V', rd') := fun h => by
  obtain ⟨rd, rd', hL, hP, hx, hA, hF, hR⟩ := markSpec_aborts (E := .anyRoom A)
  obtain ⟨_, _, _, h⟩ := h _ _ _ _ _ _ _ neverRefuseNew hL hP hx hA hF hR (newServesE_never _ _ _ _)
  cases h

theorem grantsAll_all : ∀ (pre : List CallEvent) (done l : List Nat), refuseAllNew.GrantsAll pre done l
  | _, _, [] => trivial
  | _, _, _ :: l => ⟨trivial, grantsAll_all _ _ l⟩

theorem followsNew_fail_all (rd' : ByteReader) : (obsFail rd').FollowsNew refuseAllNew :=
  ⟨trivial, fun _ _ _ _ _ _ => ⟨grantsAll_all _ _ _, trivial⟩⟩

/-- **Without `NewServesE` the return is false**: `markSpec_aborts`'s
execution follows a `new[]` that refuses everything. -/
example : ¬ ∀ (spec : CodeSpec) (args : List Nat) (V : AllocView) (rd : ByteReader) (io : ICallObs)
    (out : Outcome (Nat × AllocView × ByteReader)) (M : AllocRel) (N : NewRel),
    spec.Legal (.anyRoom A) args V rd → spec.Progress A args V rd → spec.Exec args V rd io out →
    AllocServesE A (CallState.entry args V rd) spec.globals (spec.bound args V.heap) M →
    io.Follows (CallState.entry args V rd) M → V.Room A (spec.bound args V.heap) →
    io.FollowsNew N → ∃ r V' rd', out = .ok (r, V', rd') := fun h => by
  obtain ⟨rd, rd', hL, hP, hx, hA, hF, hR⟩ := markSpec_aborts (E := .anyRoom A)
  obtain ⟨_, _, _, h⟩ := h _ _ _ _ _ _ _ refuseAllNew hL hP hx hA hF hR (followsNew_fail_all rd')
  cases h

/-- The walk from `Vf`'s root makes its first request, of 256 bytes. -/
theorem walk₀ (rd : ByteReader) : ∃ w u, (IsScalar w ∨ 0 < (CallEvent.after (s₀ rd) []).held w) ∧
    w < addrSpace ∧ MarkMtPre w (CallEvent.after (s₀ rd) []).view ∧
    MarkFails isUnshared markMtRc (CallEvent.after (s₀ rd) []).view.heap w (([] : List Nat).length + 1) u ∧
    u.reqs.take (([] : List Nat).length + 1) = [] ++ [256] :=
  ⟨0x100, tf1, .inr held₀, by decide, preF, failsF, by rw [tf1_reqs]; rfl⟩

/-- **`NewServesE` has content**: a `new[]` that refuses everything does
not serve `markSpec`'s bound. -/
theorem not_newServesE_all (rd : ByteReader) (G : Nat → Prop) (M : AllocRel) :
    ¬ NewServesE A (s₀ rd) G 256 M refuseAllNew := fun h =>
  h [] [] 256 ⟨_, .nil _, trivial⟩ trivial trivial trivial (walk₀ rd) (by simp [CallEvent.requests, align8]) trivial

/-! ## The mark's earlier requests are counted -/

/-- The walk from `Vf2`'s root fails at its second request. -/
theorem failsF2 : MarkFails isUnshared markMtRc Vf2.heap 0x100 2 tf2 :=
  ⟨MarkWalk.start Vf2.heap 0x100, .refl _,
    .mark (x := 0x100) (rest := []) (o := of2) rfl (by decide) of2_at (by decide), by decide,
    by rw [tf2_reqs]; decide⟩

/-- A `new[]` that refuses only the second request, of 512 bytes after
256. -/
def refuseSecond : NewRel := fun _ prior n b => b = true ∨ (prior = [256] ∧ n = 512)

theorem newServesE_second (s : CallState) (G : Nat → Prop) (M : AllocRel) :
    NewServesE A s G 600 M refuseSecond := by
  intro evs prior n _ _ _ _ _ hle h
  rcases h with h | ⟨rfl, rfl⟩
  · exact Bool.false_ne_true h
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, align8] at hle
    omega

/-- **At 768 it does not serve**: the walk's second request, after the
first granted, totals 768. -/
theorem not_newServesE_second (rd : ByteReader) (G : Nat → Prop) (M : AllocRel) :
    ¬ NewServesE A (s₂ rd) G 768 M refuseSecond := fun h =>
  h [] [256] 512 ⟨_, .nil _, trivial⟩ trivial trivial ⟨.inl rfl, trivial⟩
    ⟨0x100, tf2, .inr held₀, by decide, preF2, failsF2, by rw [tf2_reqs]; rfl⟩ (by simp [CallEvent.requests, align8]) (.inr ⟨rfl, rfl⟩)

/-- The observation of the second request refused. -/
def obsFail2 (V : AllocView) (rd : ByteReader) : ICallObs := ⟨[], some (.markFailed 0x100 [256] 512 V rd)⟩

theorem demand_fail2 (s : CallState) (V : AllocView) (rd : ByteReader) : (obsFail2 V rd).demand s = 768 := by
  simp [obsFail2, ICallObs.demand, ICallObs.requests, CallEvent.requests, ICallEnd.request, align8]

/-- **So no spec listing the failure is legal at 600**: the relation
serving at 600 constrains no legal execution's failure there. -/
theorem not_legal_600 {E : RuntimeEnv A} (spec : CodeSpec) (args : List Nat) (V V' : AllocView)
    (rd rd' : ByteReader) (hx : spec.Exec args V rd (obsFail2 V' rd') .abort)
    (hb : spec.bound args V.heap = 600) : ¬ spec.Legal E args V rd := fun hL => by
  have := (hL _ _ hx).2
  rw [demand_fail2, hb] at this
  omega

/-! ## The combined budget is strictly weaker than `new[]`'s alone -/

/-- `Vf`'s free gap at `0x1000`. -/
theorem freshF : Vf.FreshBlock (.anyRoom A) 256 0x1000 := by
  refine ⟨by decide, show 0x1000 + 256 ≤ 2 ^ 48 by decide, by decide, fun a o ho => ?_,
    fun b hb => by simp [Vf, AllocView.ofHeap] at hb, fun b hb => by simp [Vf, AllocView.ofHeap] at hb⟩
  have h1 := mem_of_lookup (l := MarkSpill.lf) ho
  simp only [MarkSpill.lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact .inr (by decide)

/-- The state after a 248-byte allocation at `0x1000` from the entry. -/
def t₄ (rd : ByteReader) : CallState :=
  ⟨{ Vf with pending := (0x1000, 248) :: Vf.pending }, rd, argRefs [0x100], [(0x1000, 248)], []⟩

theorem iRun₄ (rd : ByteReader) : IRun (.anyRoom A) Q (s₀ rd) [.own (t₄ rd)] (t₄ rd) := by
  obtain ⟨hn, hE, hok, hap⟩ := freshF.shrink (m := 248) (by decide) (by decide)
  exact .own (.alloc (show (0x1000 : Nat) < 2 ^ 48 by decide) (show 0x1000 + 248 ≤ 2 ^ 48 by decide)
    (by decide) ⟨hn, hE, hok, hap, rfl, fun _ _ => rfl⟩) (.nil _)

theorem requests₄ (rd : ByteReader) : CallEvent.requests (s₀ rd) [.own (t₄ rd)] = [248] := by
  simp [CallEvent.requests, CallEvent.request, CallState.grant, t₄, CallState.entry]

theorem walk₄ (rd : ByteReader) : ∃ w u, (IsScalar w ∨ 0 < (CallEvent.after (s₀ rd) [.own (t₄ rd)]).held w) ∧
    w < addrSpace ∧ MarkMtPre w (CallEvent.after (s₀ rd) [.own (t₄ rd)]).view ∧
    MarkFails isUnshared markMtRc (CallEvent.after (s₀ rd) [.own (t₄ rd)]).view.heap w
      (([] : List Nat).length + 1) u ∧
    u.reqs.take (([] : List Nat).length + 1) = [] ++ [256] :=
  ⟨0x100, tf1, .inr held₀, by decide, preF, failsF, by rw [tf1_reqs]; rfl⟩

/-- A walk's growth requests are at least 256 bytes. -/
theorem markFails_ge {H : LeanHeap} {w k : Nat} {u : MarkWalk}
    (h : MarkFails isUnshared markMtRc H w k u) : ∀ n ∈ u.reqs, 256 ≤ n := by
  obtain ⟨s, hr, hs, -, -⟩ := h
  have h1 := hr.cap (by simp [MarkWalk.start, markWorklistInline]) (by simp [MarkWalk.start])
  exact (hs.cap h1.1 h1.2).2

/-- A `new[]` that refuses a growth request after any Lean request. -/
def refuseAfter (s : CallState) : NewRel :=
  fun evs _ _ b => b = true ∨ 0 < ((CallEvent.requests s evs).map align8).sum

theorem le_align8 (n : Nat) : n ≤ align8 n := by unfold align8; omega

/-- **It serves the combined demand at 256**: a refused growth request
(at least 256 bytes) after a Lean request totals more. -/
theorem newServesE_after (s : CallState) (G : Nat → Prop) (M : AllocRel) :
    NewServesE A s G 256 M (refuseAfter s) := by
  rintro evs prior n - - - - ⟨w, u, -, -, -, hf, htake⟩ hle h
  rcases h with h | h
  · exact Bool.false_ne_true h
  · have hn : 256 ≤ n := markFails_ge hf n (List.mem_of_mem_take (by rw [htake]; simp))
    have := le_align8 n
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hle
    omega

/-- **It does not serve a budget of `new[]`'s requests alone at 256**
(`NewServesE.of_markReqs`'s hypothesis): after the 248-byte allocation,
the growth alone is 256. -/
theorem not_markReqs_after (rd : ByteReader) :
    ¬ ∀ evs prior n, (∃ t, IRun (.anyRoom A) Q (s₀ rd) evs t ∧ CallEvent.SeqX (s₀ rd) evs) →
      neverRefuse.Reaches (s₀ rd) [] (CallEvent.states (s₀ rd) evs) →
      (refuseAfter (s₀ rd)).Grants [] evs → (refuseAfter (s₀ rd)).GrantsAll evs [] prior →
      (∃ w u, (IsScalar w ∨ 0 < (CallEvent.after (s₀ rd) evs).held w) ∧ w < addrSpace ∧
        MarkMtPre w (CallEvent.after (s₀ rd) evs).view ∧
        MarkFails isUnshared markMtRc (CallEvent.after (s₀ rd) evs).view.heap w (prior.length + 1) u ∧
        u.reqs.take (prior.length + 1) = prior ++ [n]) →
      (evs.flatMap CallEvent.markReqs ++ prior ++ [n]).sum ≤ 256 → ¬ refuseAfter (s₀ rd) evs prior n false :=
  fun h => h [.own (t₄ rd)] [] 256 ⟨_, iRun₄ rd, trivial⟩ (reaches_never _ _ _) ⟨trivial, trivial⟩ trivial
    (walk₄ rd) (by simp [CallEvent.markReqs]) (.inr (by rw [requests₄]; decide))

/-! ## Index alignment -/

/-- Two marks, of one request and of two, and a third that fails at its
first. -/
def ev₁ : CallEvent := .mark 0x100 [256] Vf fun _ => none
def ev₂ : CallEvent := .mark 0x200 [512, 1024] Vf fun _ => none

/-- A `new[]` that answers only at the right index: the first mark's
request after no event, the second's after one, the third's refusal
after two. -/
def atIndex : NewRel := fun pre done r b =>
  (b = true ∧ ((pre.length = 0 ∧ done = [] ∧ r = 256) ∨ (pre.length = 1 ∧ done = [] ∧ r = 512) ∨
    (pre.length = 1 ∧ done = [512] ∧ r = 1024))) ∨ (b = false ∧ pre.length = 2 ∧ done = [] ∧ r = 256)

/-- **The observation follows it**: each mark's requests are granted
after the events before it, and the failure after both. -/
theorem followsNew_atIndex (V : AllocView) (rd : ByteReader) :
    (⟨[ev₁, ev₂], some (.markFailed 0x300 [] 256 V rd)⟩ : ICallObs).FollowsNew atIndex := by
  refine ⟨?_, fun w prior n V' rd' h => ?_⟩
  · simp [NewRel.Grants, NewRel.GrantsAll, atIndex, ev₁, ev₂, CallEvent.markReqs]
  · simp only [Option.some.injEq, ICallEnd.markFailed.injEq] at h
    obtain ⟨-, rfl, rfl, -, -⟩ := h
    simp [NewRel.GrantsAll, atIndex]

/-- An index counting each mark's own event (`evs.take (i + 1)`) is not
`Grants`'s: the first mark's request is not `atIndex`'s after itself. -/
example : ¬ atIndex [ev₁] [] 256 true := by simp [atIndex]

/-- `NewRel.grants_iff` at the second mark: its requests at the one
event before it. -/
example : atIndex.Grants [] [ev₁, ev₂] ↔
    ∀ i (h : i < [ev₁, ev₂].length), atIndex.GrantsAll ([] ++ [ev₁, ev₂].take i) [] [ev₁, ev₂][i].markReqs :=
  NewRel.grants_iff _ _ _

/-! ## A completed mark's requests are counted -/

/-- A run's marks' growth requests are at least 256 bytes. -/
theorem iRun_markReqs_ge {E : RuntimeEnv A} {G : Nat → Prop} {s u : CallState} {evs : List CallEvent}
    (h : IRun E G s evs u) : ∀ r ∈ evs.flatMap CallEvent.markReqs, 256 ≤ r := by
  induction h with
  | nil => simp
  | own _ _ ih => simpa [CallEvent.markReqs] using ih
  | env _ ih => simpa [CallEvent.markReqs] using ih
  | mark _ _ _ _ hret _ ih =>
    obtain ⟨t, hr, -, rfl, -⟩ := hret
    intro r hr'
    simp only [List.flatMap_cons, CallEvent.markReqs, List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · exact (hr.cap (by simp [MarkWalk.start, markWorklistInline]) (by simp [MarkWalk.start])).2 r hr'
    · exact ih r hr'
  | refSwap _ _ ih => simpa [CallEvent.markReqs] using ih

/-- A `new[]` that refuses every growth request after a mark that grew
its worklist. -/
def refuseAfterSpill : NewRel := fun evs _ _ b => b = true ∨ evs.flatMap CallEvent.markReqs ≠ []

/-- **It serves at 511**: the completed mark's requests (at least 256
bytes) count in the budget, beside the refused one's (at least 256). -/
theorem newServesE_afterSpill (s : CallState) (G : Nat → Prop) (M : AllocRel) :
    NewServesE A s G 511 M refuseAfterSpill := by
  rintro evs prior n ⟨t, hI, -⟩ - - - ⟨w, u, -, -, -, hf, htake⟩ hle h
  rcases h with h | h
  · exact Bool.false_ne_true h
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
    have h1 := iRun_markReqs_ge hI r hr
    have h2 : (([r].map align8).sum) ≤ ((CallEvent.requests s evs).map align8).sum :=
      sum_le_of_sublist (((List.singleton_sublist.mpr hr).trans (CallEvent.markReqs_sublist s evs)).map align8)
    have hn : 256 ≤ n := markFails_ge hf n (List.mem_of_mem_take (by rw [htake]; simp))
    have := le_align8 n
    have := le_align8 r
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at hle h2
    omega

/-- A budget calculation on a reachable prefix: the completed spilling
mark is one, the relation would refuse there, and its request counts 256
toward a next request's budget. (No held root makes a next request
here, the fixture's one root being marked; on two roots,
`not_newServesE_afterSpill_512` refuses exactly at the combined
demand.) -/
example : ∃ rd rd', (∃ t, IRun (.anyRoom A) Q (s₀ rd) [.mark 0x100 [256] Vf1 rd'] t ∧
      CallEvent.Seq (s₀ rd) [.mark 0x100 [256] Vf1 rd']) ∧
    refuseAfterSpill [.mark 0x100 [256] Vf1 rd'] [] 256 false ∧
    ((CallEvent.requests (s₀ rd) [.mark 0x100 [256] Vf1 rd'] ++ [] ++ [256]).map align8).sum = 512 := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  obtain ⟨⟨-, -, u, hrun, -⟩, hseq, -⟩ :=
    sCallPost_ret (E := .anyRoom A) (P := (markSpec rd').policy) hV hw hV'
  exact ⟨rd, rd', ⟨u, hrun, hseq⟩, .inr (by simp [CallEvent.markReqs]),
    by simp [CallEvent.requests, CallEvent.request, align8]⟩

/-! ## The budget is the call's, not a root's: two roots -/

/-- Two 17-field roots, at `0x100` and `0x200`. -/
def lf2r : List (Nat × Obj) := [(0x100, of), (0x200, of)]

def V2r : AllocView := .ofHeap (.ofList lf2r)

/-- The view after the first root's mark. -/
def V2r1 : AllocView := { V2r with heap := V2r.heap.markRc [0x100] markMtRc }

/-- The entry of a call on both roots. -/
abbrev s2r (rd : ByteReader) : CallState := CallState.entry [0x100, 0x200] V2r rd

theorem of_at2r : V2r.heap 0x100 = some of := rfl
theorem of_at2r' : V2r1.heap 0x200 = some of := rfl

theorem pre2r : MarkMtPre 0x100 V2r := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have h1 := mem_of_lookup (l := lf2r) ho
  simp only [lf2r, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
  rcases h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [of]

theorem pre2r' : MarkMtPre 0x200 V2r1 := by
  refine ⟨.inr rfl, fun M hM c hc o ho sz fs => ?_⟩
  have : V2r1.heap c = some o := ho
  by_cases h1 : c = 0x100
  · subst h1
    have e : V2r1.heap 0x100 = some (⟨markMtRc 1, 144, 17, 0⟩, of.2) := by decide
    rw [e] at this; cases this; simp [of]
  · have h2 : V2r1.heap c = V2r.heap c := by simp [V2r1, LeanHeap.markRc, h1]
    rw [h2] at this
    have h3 := mem_of_lookup (l := lf2r) this
    simp only [lf2r, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    rcases h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [of]

theorem markSet2r : MarkSet isUnshared V2r.heap 0x100 [0x100] := by
  have h := markSet_of_check (P := isUnshared) (H := V2r.heap) (r := 0x100) (fuel := 1) (by decide)
  rwa [show markClosure isUnshared V2r.heap 1 (markStart isUnshared V2r.heap 0x100) = [0x100] by decide]
    at h

/-- Pops of tagged scalars run the worklist down, changing nothing else. -/
theorem skips : ∀ (xs : List Nat) (s : MarkWalk), s.todo = xs → (∀ x ∈ xs, IsScalar x) →
    MarkRun isUnshared markMtRc s { s with todo := [] }
  | [], s, h, _ => by
    have : { s with todo := [] } = s := by cases s; simp_all
    rw [this]; exact .refl _
  | x :: xs, s, h, hs =>
    .step (.skip (x := x) (rest := xs) h (.inl (hs x List.mem_cons_self)))
      (skips xs { s with todo := xs } rfl fun y hy => hs y (List.mem_cons_of_mem _ hy))

/-- The first root's walk, after its marking iteration. -/
def tr1 : MarkWalk := of.2.markPushList.foldl MarkWalk.push
  ⟨V2r.heap.setRc 0x100 (markMtRc of.1.rc), [], markWorklistInline, [], [0x100]⟩

theorem tr1_reqs : tr1.reqs = [256] := by decide
theorem tr1_todo : tr1.todo = List.replicate 17 1 := by decide
theorem tr1_done : tr1.done = [0x100] := by decide

/-- **The first root's mark returns**, its one request granted. -/
theorem markRet2r {rd rd' : ByteReader} (hw : MarkWrites [0x100] markMtRc V2r rd V2r1 rd') :
    MarkRet V2r.heap rd 0x100 [256] V2r1.heap rd' := by
  refine ⟨{ tr1 with todo := [] },
    .step (.mark (x := 0x100) (rest := []) (o := of) rfl (by decide) of_at2r (by decide))
      (skips _ tr1 tr1_todo (by simp [IsScalar])), rfl, tr1_reqs, ?_, ?_, ?_⟩
  · intro c hc
    simp only [tr1_done, List.mem_singleton] at hc
    subst hc
    decide
  · intro c hc o ho
    simp only [tr1_done, List.mem_singleton] at hc
    subst hc
    exact hw.2.2 _ (List.mem_singleton_self _) o ho
  · intro c hc o ho y h1 h2
    simp only [tr1_done, List.mem_singleton] at hc
    subst hc
    exact hw.2.1 y fun c hc => by simp only [List.mem_singleton] at hc; subst hc; omega

/-- The second root's walk fails at its first request, after the first
root's mark. -/
theorem fails2r : MarkFails isUnshared markMtRc V2r1.heap 0x200 1
    (of.2.markPushList.foldl MarkWalk.push
      ⟨V2r1.heap.setRc 0x200 (markMtRc of.1.rc), [], markWorklistInline, [], [0x200]⟩) :=
  ⟨MarkWalk.start V2r1.heap 0x200, .refl _,
    .mark (x := 0x200) (rest := []) (o := of) rfl (by decide) of_at2r' (by decide), by decide, by decide⟩

theorem writes2r : ∃ rd rd', MarkWrites [0x100] markMtRc V2r rd V2r1 rd' := by
  obtain ⟨rd', hw⟩ := markWrites_exists V2r (fun _ => none) markMtRc (M := [0x100]) (by decide)
  exact ⟨_, rd', hw⟩

/-- **Refused exactly at the combined demand**: a `new[]` refusing every
request after a spilling mark serves at 511 (`newServesE_afterSpill`),
but not at 512: after the first root's mark (its 256-byte request
granted), the second root's first request, 256 bytes, totals 512. A
budget per root (each mark's requests alone, 256) would not reach it. -/
theorem not_newServesE_afterSpill_512 : ∃ rd, ¬ NewServesE A (s2r rd) Q 512 neverRefuse refuseAfterSpill := by
  obtain ⟨rd, rd', hw⟩ := writes2r
  refine ⟨rd, fun h => ?_⟩
  have hI : IRun (.anyRoom A) Q (s2r rd) [.mark 0x100 [256] V2r1 rd'] ((s2r rd).withView V2r1 rd') :=
    .mark (.inr (show 0 < argRefs [0x100, 0x200] 0x100 by decide)) (by decide) pre2r
      (fun h => by
        rcases h with h | ⟨o, ho, hP⟩
        · exact absurd h (by decide)
        · change V2r.heap 0x100 = some o at ho
          rw [of_at2r] at ho; cases ho; exact absurd hP (by decide))
      (markRet2r hw) (.nil _)
  have hseq : CallEvent.Seq (s2r rd) [.mark 0x100 [256] V2r1 rd'] := ⟨⟨[0x100], markSet2r, hw⟩, trivial⟩
  exact h [.mark 0x100 [256] V2r1 rd'] [] 256 ⟨_, hI, hseq.seqX⟩ (by
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, trivial⟩)
    ⟨⟨.inl rfl, trivial⟩, trivial⟩ trivial
    ⟨0x200, _, .inr (show 0 < argRefs [0x100, 0x200] 0x200 by decide), by decide, pre2r', fails2r, by decide⟩
    (by simp [CallEvent.requests, CallEvent.request, align8]) (.inr (by simp [CallEvent.markReqs]))

/-- **Each root's requests alone are within 256**: the first mark's, and
the second's, so a budget per mark would promise the refused request at
256; the combined one counts 512. -/
example : ([256] : List Nat).sum ≤ 256 ∧ ([] ++ [256] : List Nat).sum ≤ 256 := by decide

/-! ## Reachability -/

/-- A Lean allocator that refuses every request. -/
def refuseAllLean : AllocRel := fun _ _ r => r = none

theorem grants_of_reaches : ∀ (s : CallState) (pre tr : List CallState), refuseAllLean.Reaches s pre tr →
    s.grants tr = []
  | _, _, [], _ => rfl
  | s, pre, t :: tr, ⟨hg, _, hr⟩ => by
    simp only [CallState.grants, List.append_eq_nil_iff]
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun b hb => ?_, grants_of_reaches t _ tr hr⟩
    cases hg b hb

/-- A `new[]` that refuses after any Lean grant. -/
def refuseAfterGrant (s : CallState) : NewRel :=
  fun evs _ _ b => b = true ∨ s.grants (CallEvent.states s evs) ≠ []

/-- **It serves, whatever the budget**: it misbehaves only after a grant
the Lean allocator never makes. -/
theorem newServesE_afterGrant (s : CallState) (G : Nat → Prop) (B : Nat) :
    NewServesE A s G B refuseAllLean (refuseAfterGrant s) := by
  rintro evs _ _ - hR - - - - h
  rcases h with h | h
  · exact Bool.false_ne_true h
  · exact h (grants_of_reaches _ _ _ hR)

/-- **Without the reachability antecedent it does not serve**: after the
248-byte grant. -/
theorem not_afterGrant_unreached (rd : ByteReader) :
    ¬ ∀ evs prior n, (∃ t, IRun (.anyRoom A) Q (s₀ rd) evs t ∧ CallEvent.SeqX (s₀ rd) evs) →
      (refuseAfterGrant (s₀ rd)).Grants [] evs → (refuseAfterGrant (s₀ rd)).GrantsAll evs [] prior →
      (∃ w u, (IsScalar w ∨ 0 < (CallEvent.after (s₀ rd) evs).held w) ∧ w < addrSpace ∧
        MarkMtPre w (CallEvent.after (s₀ rd) evs).view ∧
        MarkFails isUnshared markMtRc (CallEvent.after (s₀ rd) evs).view.heap w (prior.length + 1) u ∧
        u.reqs.take (prior.length + 1) = prior ++ [n]) →
      ((CallEvent.requests (s₀ rd) evs ++ prior ++ [n]).map align8).sum ≤ 1024 →
      ¬ refuseAfterGrant (s₀ rd) evs prior n false :=
  fun h => h [.own (t₄ rd)] [] 256 ⟨_, iRun₄ rd, trivial⟩ ⟨trivial, trivial⟩ trivial (walk₄ rd)
    (by rw [requests₄]; decide)
    (.inr (by simp [CallEvent.states, CallEvent.next, CallState.grants, CallState.grant, t₄, CallState.entry]))

/-- A `new[]` that refuses the second request and never answers the
first. -/
def refuseUngranted : NewRel := fun _ prior _ b => b = false ∧ prior = [256]

/-- **It serves**: its refusal follows a request it never granted. -/
theorem newServesE_ungranted (s : CallState) (G : Nat → Prop) (B : Nat) (M : AllocRel) :
    NewServesE A s G B M refuseUngranted := by
  rintro evs prior n - - - hGA - - ⟨-, rfl⟩
  exact Bool.false_ne_true hGA.1.1.symm

/-- **Without the granted-requests antecedent it does not serve** at
`Vf2`'s second request. -/
theorem not_ungranted (rd : ByteReader) :
    ¬ ((∃ t, IRun (.anyRoom A) Q (s₂ rd) [] t ∧ CallEvent.SeqX (s₂ rd) []) →
      (∃ w u, (IsScalar w ∨ 0 < (CallEvent.after (s₂ rd) []).held w) ∧ w < addrSpace ∧
        MarkMtPre w (CallEvent.after (s₂ rd) []).view ∧
        MarkFails isUnshared markMtRc (CallEvent.after (s₂ rd) []).view.heap w (([256] : List Nat).length + 1) u ∧
        u.reqs.take (([256] : List Nat).length + 1) = [256] ++ [512]) →
      ((CallEvent.requests (s₂ rd) [] ++ [256] ++ [512]).map align8).sum ≤ 768 →
      ¬ refuseUngranted [] [256] 512 false) :=
  fun h => h ⟨_, .nil _, trivial⟩ ⟨0x100, tf2, .inr held₀, by decide, preF2, failsF2, by rw [tf2_reqs]; rfl⟩
    (by simp [CallEvent.requests, align8]) ⟨rfl, rfl⟩

/-! ## S2's D is strict -/

/-- The state after `markSpec`'s mark. -/
abbrev X₁ (rd rd' : ByteReader) : CallState := (s₀ rd).withView Vf1 rd'

/-- A Lean allocator that refuses a word after the mark alone. -/
def refuseAfterMark (rd rd' : ByteReader) : AllocRel :=
  fun tr n r => r.isSome = true ∨ (tr = [X₁ rd rd'] ∧ align8 n = 8)

theorem foldl_push_reqs : ∀ (ws : List Nat) (s : MarkWalk), ∀ r ∈ s.reqs, r ∈ (ws.foldl MarkWalk.push s).reqs
  | [], _, _, h => h
  | w :: ws, s, r, h => foldl_push_reqs ws (s.push w) r (by
    unfold MarkWalk.push; split
    · exact h
    · exact List.mem_append_left _ h)

theorem markRun_reqs_mono {P : Int → Bool} {f : Int → Int} {s t : MarkWalk} (h : MarkRun P f s t) :
    ∀ r ∈ s.reqs, r ∈ t.reqs := by
  induction h with
  | refl => exact fun _ h => h
  | step hs _ ih =>
    intro r hr
    apply ih
    cases hs with
    | skip => exact hr
    | mark => exact foldl_push_reqs _ _ r hr

/-- **A mark of `Vf`'s root that returns makes a growth request.** -/
theorem markRet_reqs {rd rd' : ByteReader} {reqs : List Nat} {H : LeanHeap}
    (h : MarkRet Vf.heap rd 0x100 reqs H rd') : 256 ∈ reqs := by
  obtain ⟨t, hr, htodo, rfl, -⟩ := h
  cases hr with
  | refl => cases htodo
  | step hs hr' =>
    apply markRun_reqs_mono hr'
    cases hs with
    | skip hx h =>
      simp only [MarkWalk.start, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rcases h with h | ⟨o, ho, hP⟩
      · exact absurd h (by decide)
      · change Vf.heap 0x100 = some o at ho
        rw [of_at] at ho; cases ho; exact absurd hP (by decide)
    | mark hx _ ho _ =>
      simp only [MarkWalk.start, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      change Vf.heap 0x100 = some _ at ho
      rw [of_at] at ho; cases ho
      decide

theorem argRefs_pos {w : Nat} (h : 0 < argRefs [0x100] w) : w = 0x100 := by
  simp only [argRefs] at h
  split at h
  · omega
  · simp only [List.count_singleton] at h
    split at h
    · next he => exact (beq_iff_eq.mp he).symm
    · omega

theorem Vf_ne_Vf1 : Vf ≠ Vf1 := fun h => by
  have := congrArg (fun V : AllocView => V.heap 0x100) h
  revert this; decide

/-- **`AllocServesE` holds at 8**: the only run whose states are the
mark's after-state made the mark's 256-byte request (no operation marks
a count, `CallStep.heapRcOK`; no ref exchange applies, `Vf` holding no
reference cell), so a word more exceeds 8. -/
theorem allocServesE_afterMark (rd rd' : ByteReader) :
    AllocServesE A (s₀ rd) Q 8 (refuseAfterMark rd rd') := by
  intro _ evs n ⟨t, hI, hseq⟩ _ hn hle h
  rcases h with h | ⟨hst, h8⟩
  · cases h
  match evs, hI, hseq, hst with
  | [.own u], .own hs _, _, hst =>
    simp only [CallEvent.states, CallEvent.next, List.cons.injEq, and_true] at hst
    subst hst
    have := CallStep.heapRcOK hs heapRcOK_Vf
    exact absurd (this 0x100 ofm (show Vf1.heap 0x100 = some ofm by decide)) (by unfold RcOK; decide)
  | [.mark w reqs V rd''], .mark hdom _ _ hsame hret _, _, hst =>
    simp only [CallEvent.states, CallEvent.next, List.cons.injEq, and_true] at hst
    have hV : V = Vf1 := congrArg CallState.view hst
    subst hV
    rcases hdom with hsc | hpos
    · exact Vf_ne_Vf1 (hsame (.inl hsc)).1.symm
    · have hw := argRefs_pos hpos
      subst hw
      have h256 := markRet_reqs hret
      have : 256 ≤ (reqs.map align8).sum := by
        have := sum_le_of_sublist ((List.singleton_sublist.mpr h256).map align8)
        simpa [align8] using this
      simp only [CallEvent.requests, CallEvent.request, List.append_nil, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
      omega
  | [.env _ _], _, hseq, _ => exact hseq.elim
  | [.refSwap _ x _], .refSwap hsw _, _, _ =>
    obtain ⟨o, _, _, _, _, -, ho, hr, -⟩ := hsw
    have h1 := mem_of_lookup (l := MarkSpill.lf) ho
    simp only [MarkSpill.lf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases hr
  | [], _, _, hst => cases hst
  | _ :: _ :: _, _, _, hst => simp [CallEvent.states] at hst

/-- **The grants-only form fails at 8**: after the mark, which granted
no Lean block, the allocator refuses a word. -/
theorem not_grants_afterMark : ∃ rd rd', ¬ ((s₀ rd).view.Room A 8 → ∀ evs n,
    (∃ t, IRun (.anyRoom A) Q (s₀ rd) evs t ∧ CallEvent.SeqX (s₀ rd) evs) →
    (refuseAfterMark rd rd').Reaches (s₀ rd) [] (CallEvent.states (s₀ rd) evs) → 0 < n →
    (((((s₀ rd).grants (CallEvent.states (s₀ rd) evs)).map (·.2)) ++ [n]).map align8).sum ≤ 8 →
    ¬ refuseAfterMark rd rd' (CallEvent.states (s₀ rd) evs) n none) := by
  obtain ⟨rd, rd', hV, hw, hV'⟩ := writesF
  refine ⟨rd, rd', fun h => ?_⟩
  obtain ⟨⟨-, -, u, hrun, -⟩, hseq, -⟩ := sCallPost_ret (E := .anyRoom A) (P := (markSpec rd').policy) hV hw hV'
  refine h (roomF.mono (by decide)) [.mark 0x100 [256] Vf1 rd'] 8 ⟨u, hrun, hseq.seqX⟩
    ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩ (by decide) ?_ (.inr ⟨rfl, rfl⟩)
  simp [CallEvent.states, CallEvent.next, CallState.grants, CallState.grant_withView, align8]

/-! ## A ref exchange before a failed mark

`NewServesE`'s prefixes are `CallEvent.SeqX`'s: the call's own exchanges
of a reference admitted. On `MarkSpill.lean`'s 17-field root at `0x100`
beside `RelyAccess.lean`'s multi-threaded ref at `0x300` (holding
`lean_box(0)`), the call exchanges the ref's word for `lean_box(1)` and
then marks the root, whose first growth request is 256 bytes. The
prefix is not `CallEvent.Seq`, so the premise read over `Seq` promises
nothing after it: a relation that may refuse every request after an
exchange meets that form everywhere, and `NewServesE` excludes it. -/

/-- The multi-threaded ref, and the same ref after its exchange. -/
abbrev Rx : Obj := LeanObjectModelTests.RelyAccess.RefWriteBytes.R
abbrev Rx₂ : Obj := LeanObjectModelTests.RelyAccess.RefWriteBytes.R₂

def lx : List (Nat × Obj) := [(0x100, of), (0x300, Rx)]

def lx₁ : List (Nat × Obj) := [(0x100, of), (0x300, Rx₂)]

def Vx : AllocView := .ofHeap (.ofList lx)

/-- The entry of a call holding the root and the ref. -/
abbrev sx : CallState := CallState.entry [0x100, 0x300] Vx (readerOf lx)

/-- The state after the exchange. -/
def tx : CallState :=
  ⟨{ Vx with heap := Vx.heap.set 0x300 (Rx.1, .sealed .ref 16 [3]) }, readerOf lx₁,
    fun q => argRefs [0x100, 0x300] q + Rx.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    [], []⟩

theorem writesX : WritesOnly (readerOf lx) (readerOf lx₁) 0x300 Rx.extent := fun x hx => by
  have h1 : ¬ (0x300 ≤ x ∧ x < 0x300 + Rx.encode.length) := by
    have : Rx.encode.length = 16 := by decide
    have : Rx.extent = 16 := rfl
    omega
  have h2 : ¬ (0x300 ≤ x ∧ x < 0x300 + Rx₂.encode.length) := by
    have : Rx₂.encode.length = 16 := by decide
    have : Rx.extent = 16 := rfl
    omega
  show readerOf lx₁ x = readerOf lx x
  simp only [readerOf, lx, lx₁, List.find?]
  rw [decide_eq_false h1, decide_eq_false h2]

set_option maxRecDepth 8000 in
/-- The exchange of the ref's word is the contract's (`RefSwapEffect`). -/
theorem effectX : RefSwapEffect A Q .swap sx 0x300 tx := by
  refine ⟨Rx, 16, 1, 3, readerOf lx₁, .root (.inl (show 0 < argRefs [0x100, 0x300] 0x300 by decide)),
    rfl, rfl, ⟨?_, ?_⟩, .inl ⟨?_, .inr (.inl ?_)⟩, fun q => ?_, writesX, ?_, rfl⟩
  · decide
  · decide
  · show (-1 : Int) ≤ 0
    decide
  · decide
  · rw [show ObjBody.refs (.sealed .ref 16 [3]) = [] by decide]; exact Nat.zero_le _
  · decide

/-- **The exchanging prefix is in `NewServesE`'s domain**: a run of the
rules, sequential with its exchanges admitted. -/
theorem swapX_prefix : ∃ u, IRun (.anyRoom A) Q sx [.refSwap .swap 0x300 tx] u ∧
    CallEvent.SeqX sx [.refSwap .swap 0x300 tx] :=
  ⟨tx, .refSwap effectX (.nil _), trivial⟩

/-- **It is outside the domain read over `CallEvent.Seq`.** -/
theorem swapX_not_seq : ¬ CallEvent.Seq sx [.refSwap .swap 0x300 tx] := id

theorem ofX : tx.view.heap 0x100 = some of := rfl

theorem tx_held : 0 < tx.held 0x100 := by
  show 0 < argRefs [0x100, 0x300] 0x100 + Rx.2.refs.count 0x100 -
    (ObjBody.sealed .ref 16 [3]).refs.count 0x100
  decide

theorem preX : MarkMtPre 0x100 tx.view := by
  refine ⟨.inr rfl, fun M _ c _ o ho sz fs => ?_⟩
  have : tx.view.heap c = some o := ho
  by_cases h1 : c = 0x300
  · subst h1
    have e : tx.view.heap 0x300 = some (Rx.1, .sealed .ref 16 [3]) := rfl
    rw [e] at this; cases this; simp
  · have h2 : tx.view.heap c = Vx.heap c := by simp [tx, LeanHeap.set, h1]
    rw [h2] at this
    have h3 := mem_of_lookup (l := lx) this
    simp only [lx, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    rcases h3 with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · simp [of]
    · exact absurd rfl h1

/-- After the exchange the root's walk fails at its first request. -/
theorem failsX : MarkFails isUnshared markMtRc tx.view.heap 0x100 1
    (of.2.markPushList.foldl MarkWalk.push
      ⟨tx.view.heap.setRc 0x100 (markMtRc of.1.rc), [], markWorklistInline, [], [0x100]⟩) :=
  ⟨MarkWalk.start tx.view.heap 0x100, .refl _,
    .mark (x := 0x100) (rest := []) (o := of) rfl (by decide) ofX (by decide), by decide, by decide⟩

/-- The exchange's prefix is reachable under every Lean allocator: it
grants and reserves nothing. -/
theorem swapX_reaches (M : AllocRel) : M.Reaches sx [] (CallEvent.states sx [.refSwap .swap 0x300 tx]) :=
  ⟨fun _ h => by simp [CallEvent.next, CallState.grant, CallState.entry, tx] at h,
    fun _ h => by simp [CallEvent.next, CallState.reservation, CallState.entry, tx] at h, trivial⟩

/-- **`new[]`'s premise serves after the exchange**: a relation meeting
`NewServesE` at the entry with budget 256 does not refuse the root's
256-byte growth request after the call's exchange. -/
theorem newServesE_swap {M : AllocRel} {N : NewRel} (hN : NewServesE A sx Q 256 M N) :
    ¬ N [.refSwap .swap 0x300 tx] [] 256 false :=
  hN [.refSwap .swap 0x300 tx] [] 256 swapX_prefix (swapX_reaches M) ⟨trivial, trivial⟩ trivial
    ⟨0x100, _, .inr tx_held, by decide, preX, failsX, by decide⟩
    (by simp [CallEvent.requests, CallEvent.request, align8])

/-- A `new[]` that may refuse every request after an exchange of a
reference (and may grant any request). -/
def refuseAfterSwap : NewRel := fun evs _ _ b => b = true ∨ ∃ k x t, CallEvent.refSwap k x t ∈ evs

/-- **The premise read over `CallEvent.Seq` admits it everywhere**: its
prefixes have no exchange. -/
theorem seq_form_afterSwap (s : CallState) (G : Nat → Prop) (B : Nat) (M : AllocRel) :
    ∀ evs prior n, (∃ t, IRun (.anyRoom A) G s evs t ∧ CallEvent.Seq s evs) →
      M.Reaches s [] (CallEvent.states s evs) → refuseAfterSwap.Grants [] evs →
      refuseAfterSwap.GrantsAll evs [] prior →
      (∃ w u, (IsScalar w ∨ 0 < (CallEvent.after s evs).held w) ∧ w < addrSpace ∧
        MarkMtPre w (CallEvent.after s evs).view ∧
        MarkFails isUnshared markMtRc (CallEvent.after s evs).view.heap w (prior.length + 1) u ∧
        u.reqs.take (prior.length + 1) = prior ++ [n]) →
      ((CallEvent.requests s evs ++ prior ++ [n]).map align8).sum ≤ B →
      ¬ refuseAfterSwap evs prior n false := by
  rintro evs prior n ⟨_, _, hseq⟩ _ _ _ _ _ (h | ⟨k, x, t, hm⟩)
  · exact Bool.false_ne_true h
  · exact hseq.not_refSwap k x t hm

/-- **`NewServesE` excludes it**: after the exchange it may refuse the
root's first request, within the budget. -/
theorem not_newServesE_afterSwap : ¬ NewServesE A sx Q 256 neverRefuse refuseAfterSwap :=
  fun h => newServesE_swap h (.inr ⟨.swap, 0x300, tx, List.mem_singleton_self _⟩)

/-! ## Lemmas -/

example : tf1.reqs.map align8 = tf1.reqs := failsF.align8_reqs

example (obs : CallObs) (N : NewRel) : obs.toI.FollowsNew N := ICallObs.followsNew_toI obs N

end LeanObjectModelTests.SpillServe
