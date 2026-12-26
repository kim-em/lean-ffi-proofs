/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RelySteps

/-!
# Tests for `OwnDel` (OPSPLIT 3, OP3-5-DEL)

`RelySteps`' paused deletion, taken as labelled steps (`DelStepAt`): the
drop of the last reference to `P` (at `0x400`, single-threaded at 1)
starts its deletion (`startAt`); the drop of its field, the box at `0x40`
multi-threaded at `-3`, is a test (`checkAt`, which reads `-3` and opens a
release of the box at the label's thread) and an add (`commitAt`, to
`-2`); `P` is freed (`freeAt`) and the deletion ends (`finishAt`). Each is
its merged step (`DelStepAt.toDelStep`), and the test's reading agrees
with the current count (`DelObsAgree.of_current`).
- **The whole multi-threaded drop has no label** (`no_whole`): the merged
  `scanLive` from the start's state to the state after the add, which
  `RelySteps` takes as one step, is no labelled step.
- **No add without its test** (`no_commit_unopened`): from the start's
  state, no `commit`.
- **No test at a count outside the band** (`no_check_sticky`): a test
  reading `LEAN_RC_STICKY_DROP` is not a `check`.
- **The cursor** (`cursor_*`): another thread's edit at the call's run has
  no cursor (`EnvE_RDAt` excludes it), a push moves it, an erase of an
  earlier run moves it back; and the edit at the call's run itself, the
  touch of index `0` at `del a 0`, is no `EnvE_RDAt` edge (`no_env_at_own`).
- **No free of an external object** (`no_free_external`).
- **The whole drop, split** (`whole_split`): the merged pair `no_whole`
  finds no label for is `check` at the call's thread then `commit`
  (`DelStepAt.of_scanLive_band`).
- **The add with its record open** (`open_commit`): the merged drop after
  the test is `commit` (`DelStepAt.of_scanLive_open`).
- **Equal runs** (`u_erase0`, `u_erase1`, `w_erase0`, `w_erase2`): with two
  empty runs, the call's at `0`, another thread's erase is admitted only at
  `1`, though both erases leave the same list; with three, the call's at
  `1`, the erases at `0` and at `2` are both admitted, at different
  post-phases, and the call's run is the same at each (`EnvE_RDAt.run_eq`).
-/

namespace LeanObjectModelTests.OwnDel

open LeanObjectModel
open LeanObjectModelTests.RelySteps (P box V₀ held₀ s₀)
open LeanObjectModelTests.RelySteps.PausedDeletion (held₁ L₃ W₂ t₁ t₂ t₃ t₄ t₅ upd₂ wf₃)

private abbrev A : AddrProfile := .aarch64_va48

/-- The call's thread in these tests. -/
abbrev tid : Nat := 7

/-- After the test: the release of the box open for `tid`. -/
def t₁c (rd : ByteReader) : RunState :=
  ⟨{ (t₁ rd).g with dels := [⟨some (0x400, 0), [], some (tid, 0x40)⟩] }, (t₁ rd).mine,
    fun _ => False, fun _ => False, none⟩

theorem startAt (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.start tid 0x400) (single 0x400) (s₀ rd).g (t₁ rd).g :=
  .start (a := 0x400) (o := P) rfl (fun h => by cases h) (fun _ _ => ⟨nofun, nofun⟩) (by decide)
    (show held₀ 0x400 = 1 by decide) (fun _ h => by cases h) (fun _ => rfl) (hV.countWordAt rfl)
    ⟨16, List.mem_cons_self⟩ rfl
    (fun _ _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) rfl rfl rfl rfl rfl

theorem checkAt (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.check 0 tid 0x400 0 0x40 (-3)) (fun _ => 0) (t₁ rd).g (t₁c rd).g :=
  .check (i := 0) (tid := tid) (w := 0x40) (rc := -3) (r := ⟨some (0x400, 0), [], none⟩) (o := P)
    (ow := box (-3)) rfl rfl rfl rfl (by decide)
    ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl) (by decide) ⟨box (-3), rfl, rfl⟩
    (by decide) (by decide) (by decide) (by simp [t₁, GState.releasers, DelRun.releaser?])
    rfl rfl rfl rfl rfl rfl rfl

theorem upd₂' (rd : ByteReader) :
    RcUpdate (fun rc => rc + 1) 0x40 V₀ rd W₂
      (LeanObjectModelTests.RelySteps.setRcBytes rd (-2)) :=
  ⟨box (-3), rfl, rfl, LeanObjectModelTests.RelySteps.setRcBytes_writes rd (-2),
    LeanObjectModelTests.RelySteps.setRcBytes_at rd (-2)⟩

theorem commitAt (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.commit 0 tid 0x400 0 0x40) (fun _ => 0) (t₁c rd).g (t₂ rd).g :=
  .commit (r := ⟨some (0x400, 0), [], some (tid, 0x40)⟩) (o := P) (ow := box (-3)) rfl rfl rfl rfl
    (by decide) rfl (by decide) (by decide) (hV.countWordAt rfl) (hV.countApart rfl)
    (upd₂' rd) rfl rfl rfl rfl rfl

theorem freeAt (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.free 0 tid 0x400) (fun _ => 0) (t₃ rd).g (t₄ rd).g :=
  .free (k := 1) (r := ⟨some (0x400, 1), [], none⟩) (o := P) rfl rfl rfl rfl rfl
    (((wf₃ hV).1.objAt rfl).delFreeRead 1) ⟨16, List.mem_cons_self⟩ (fun _ _ => ⟨nofun, nofun⟩)
    ⟨P, 16, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl
    (show ([] : List Nat) = [0x400].erase 0x400 by decide)
    (by show ([] : List InFlight) = L₃.filter _; decide) rfl rfl

theorem finishAt (rd : ByteReader) :
    DelStepAt A (.finish 0 tid) (fun _ => 0) (t₄ rd).g (t₅ rd).g :=
  .finish rfl rfl rfl rfl rfl rfl rfl rfl

/-- Each labelled step is its merged one. -/
example (rd : ByteReader) (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (t₁ rd).g (t₁c rd).g :=
  (checkAt rd hV).toDelStep

/-- The test read the current count. -/
example (rd : ByteReader) (hV : V₀.WF A rd) :
    DelObsAgree (.check 0 tid 0x400 0 0x40 (-3)) (t₁ rd).g :=
  DelObsAgree.of_current (checkAt rd hV)

/-- The start's state has one run, at `0`. -/
theorem t₁_dels (rd : ByteReader) {i : Nat} {r : DelRun} (h : (t₁ rd).g.dels[i]? = some r) :
    i = 0 ∧ r = ⟨some (0x400, 0), [], none⟩ := by
  rcases i with _ | i
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [t₁] at h

/-- **The whole multi-threaded drop has no label.** -/
theorem no_whole (rd : ByteReader) (act : DelAct) (c : Nat → Nat) :
    ¬ DelStepAt A act c (t₁ rd).g (t₂ rd).g := by
  intro h
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl => cases hdl
  | plainLive hr ha _ ho hw _ hwo _ hgt =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha
    cases ho
    have hw' : ([0x40] : List Nat)[0]? = some _ := hw
    cases hw'; cases hwo; exact absurd hgt (by decide)
  | finalST hr ha _ ho hw _ hwo _ h1 =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha
    cases ho
    have hw' : ([0x40] : List Nat)[0]? = some _ := hw
    cases hw'; cases hwo; exact absurd h1 (by decide)
  | skip _ _ _ _ _ _ _ _ _ _ _ _ hV =>
    have h' : (W₂.heap 0x40).map (·.1.rc) = (V₀.heap 0x40).map (·.1.rc) :=
      congrArg (fun V : AllocView => (V.heap 0x40).map (·.1.rc)) hV
    exact absurd h' (by decide)
  | check hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; simp [t₁, t₂] at hdl
  | commit hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases hrel
  | finalMT hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases hrel
  | free hr ha _ ho hk =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha; cases ho
    exact absurd hk (by decide)
  | pop hr ha => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha
  | finish hr => cases (t₁_dels rd hr).2

/-- **No add without its test.** -/
theorem no_commit_unopened (rd : ByteReader) (i t a k w : Nat) (s' : GState) :
    ¬ DelStepAt A (.commit i t a k w) (fun _ => 0) (t₁ rd).g s' := by
  intro h
  cases h with
  | commit hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases hrel

/-- **No test at a count outside the band**: a test reading
`LEAN_RC_STICKY_DROP` is no `check`. -/
theorem no_check_sticky (s s' : GState) (i t a k w : Nat) :
    ¬ DelStepAt A (.check i t a k w Layout.rcStickyDrop) (fun _ => 0) s s' := by
  intro h
  cases h with
  | check _ _ _ _ _ _ _ _ _ _ hlo => exact absurd hlo (Int.lt_irrefl _)

/-- **No free of an external object**: its deletion runs the class's
finalizer (object.cpp:423-426), which is no step here. -/
theorem no_free_external (s s' : GState) (i t a size : Nat) (fs : List Nat) (h : ObjHdr)
    (ho : s.V.heap a = some (h, .sealed .external size fs)) :
    ¬ DelStepAt A (.free i t a) (fun _ => 0) s s' := by
  intro hs
  cases hs with
  | free _ _ _ ho' _ _ _ hk =>
    rw [ho] at ho'; cases ho'
    exact (hk size fs).2 rfl

/-! ## The cursor -/

/-- Another thread's edit at the call's run has no cursor. -/
example : DelsEdit.cursor 0 (.touch 0) = none ∧ DelsEdit.cursor 2 (.erase 2) = none := by decide

/-- A push moves the cursor up; an erase of an earlier run, down; any other
edit leaves it. -/
example : DelsEdit.cursor 0 .push = some 1 ∧ DelsEdit.cursor 2 (.erase 0) = some 1 ∧
    DelsEdit.cursor 2 (.erase 3) = some 2 ∧ DelsEdit.cursor 2 (.touch 1) = some 2 := by decide

/-- **The edit at the call's run is no other thread's edge**: the touch of
index `0` during the call's deletion at run `0`. -/
theorem no_env_at_own (φ₁ : PhaseRD) (s s₁ : RunState) (a : Nat) :
    ¬ EnvE_RDAt tid (.touch 0) (.del a 0) s s₁ φ₁ := by
  rintro ⟨a', i, i₁, h, -, -, -, hc⟩
  cases h
  simp [DelsEdit.cursor] at hc

/-! ## Two equal runs -/

/-- The empty run. -/
def e : DelRun := ⟨none, [], none⟩

/-- A state with two empty runs, the call's at `0`. -/
def u₀ (rd : ByteReader) : RunState :=
  ⟨{ (t₅ rd).g with dels := [e, e] }, (t₅ rd).mine, fun _ => False, fun _ => False, none⟩

/-- After another thread's `finish`: one empty run. -/
def u₁ (rd : ByteReader) : RunState :=
  ⟨{ (t₅ rd).g with dels := [e] }, (t₅ rd).mine, fun _ => False, fun _ => False, none⟩

theorem relFrame_u (rd : ByteReader) : RelFrame tid (u₀ rd) (u₁ rd) :=
  fun _ => ⟨rfl, by simp [u₀, u₁, e], rfl⟩

/-- The edge at `erase 0`, the call's run, holds for no post-phase. -/
theorem u_erase0 (rd : ByteReader) (φ₁ : PhaseRD) :
    ¬ EnvE_RDAt tid (.erase 0) (.del 0x400 0) (u₀ rd) (u₁ rd) φ₁ := by
  rintro ⟨a', i, i₁, h, -, -, -, hc⟩
  cases h
  simp [DelsEdit.cursor] at hc

/-- The edge at `erase 1` holds, the cursor kept at `0`. -/
theorem u_erase1 (rd : ByteReader) :
    EnvE_RDAt tid (.erase 1) (.del 0x400 0) (u₀ rd) (u₁ rd) (.del 0x400 0) :=
  ⟨0x400, 0, 0, rfl, rfl, relFrame_u rd, ⟨rfl, rfl⟩, rfl⟩

/-- The two edits leave the same list. -/
example : ([e, e] : List DelRun).eraseIdx 0 = [e, e].eraseIdx 1 := rfl

/-- Three empty runs, the call's at `1`. -/
def w₀ (rd : ByteReader) : RunState :=
  ⟨{ (t₅ rd).g with dels := [e, e, e] }, (t₅ rd).mine, fun _ => False, fun _ => False, none⟩

/-- Another thread's erase admitted at `0`, the cursor moved to `0`. -/
theorem w_erase0 (rd : ByteReader) :
    EnvE_RDAt tid (.erase 0) (.del 0x400 1) (w₀ rd) (u₀ rd) (.del 0x400 0) :=
  ⟨0x400, 1, 0, rfl, rfl, fun _ => ⟨rfl, by simp [w₀, u₀, e], rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- And at `2`, the cursor kept at `1`. -/
theorem w_erase2 (rd : ByteReader) :
    EnvE_RDAt tid (.erase 2) (.del 0x400 1) (w₀ rd) (u₀ rd) (.del 0x400 1) :=
  ⟨0x400, 1, 1, rfl, rfl, fun _ => ⟨rfl, by simp [w₀, u₀, e], rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- **Two different edits explain one edge** (erase at `0`, at `2`), with
different post-phases; the call's run at each post-phase's cursor is the
empty run, its run before (`EnvE_RDAt.run_eq`). -/
example (rd : ByteReader) : ∃ i₁ i₂, (PhaseRD.del 0x400 0) = .del 0x400 i₁ ∧
    (PhaseRD.del 0x400 1) = .del 0x400 i₂ ∧ (u₀ rd).g.dels[i₁]? = some e ∧
    (u₀ rd).g.dels[i₂]? = some e :=
  EnvE_RDAt.run_eq (r := e) rfl (w_erase0 rd) (w_erase2 rd)

/-! ## The whole drop, split -/

/-- **The whole multi-threaded drop is the test then the add**
(`DelStepAt.of_scanLive_band`): the merged pair `no_whole` finds no label
for, from the start's state to the state after the add, is `check` at the
call's thread, then `commit`. -/
theorem whole_split (rd : ByteReader) (hV : V₀.WF A rd) :
    ∃ s₁, DelStepAt A (.check 0 tid 0x400 0 0x40 (-3)) (fun _ => 0) (t₁ rd).g s₁ ∧
      DelStepAt A (.commit 0 tid 0x400 0 0x40) (fun _ => 0) s₁ (t₂ rd).g :=
  ⟨_, DelStepAt.of_scanLive_band (r := ⟨some (0x400, 0), [], none⟩) (o := P) (ow := box (-3))
    (rc' := -2) (by decide) (by simp [t₁, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl
    (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl) (by decide)
    ⟨box (-3), rfl, rfl, LeanObjectModelTests.RelySteps.setRcBytes_writes rd (-2),
      LeanObjectModelTests.RelySteps.setRcBytes_at rd (-2)⟩
    rfl rfl (by simp [t₁, t₂, LeanObjectModelTests.RelySteps.box]) rfl rfl (by decide)⟩

/-- **The add with its record open is `commit`'s**
(`DelStepAt.of_scanLive_open`): the merged drop at `-3` from the state after
the test, the record open, is the labelled `commit` (`commitAt`'s pair). -/
theorem open_commit (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.commit 0 tid 0x400 0 0x40) (fun _ => 0) (t₁c rd).g (t₂ rd).g :=
  DelStepAt.of_scanLive_open (r := ⟨some (0x400, 0), [], some (tid, 0x40)⟩) (o := P)
    (ow := box (-3)) (rc' := -2) rfl rfl rfl rfl (by decide) rfl (hV.countWordAt rfl) (by decide)
    ⟨box (-3), rfl, rfl, LeanObjectModelTests.RelySteps.setRcBytes_writes rd (-2),
      LeanObjectModelTests.RelySteps.setRcBytes_at rd (-2)⟩
    rfl rfl (by simp [t₁c, t₁, t₂, LeanObjectModelTests.RelySteps.box]) rfl rfl (by decide)

end LeanObjectModelTests.OwnDel
