/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.OwnDel

/-!
# The labelled deletion step's negatives (OPSPLIT 3, OP3-5-DEL)

`RelySteps`' paused deletion (`P` at `0x400`, its one field the box at
`0x40`, multi-threaded at `-3`), and `PushPop`'s worklist, at state pairs
the merged deletion step (`DelStep`) admits and the labelled one
(`DelStepAt`) does not, or admits only under another label. Each
reached pre-state comes from the discipline's state by steps: the
deletion's start, `tid`'s test (`OwnDel`'s `startAt`, `checkAt`), merged
steps, and primitive steps (`EnvPrim`).
- **A test at another thread** (`no_check_tid`): the merged test at
  `tid'` (`scanCheck'`) is no `check` labelled `tid`; it is `check`
  labelled `tid'` (`checkAt'`).
- **Fixed labels with a release open** (`no_finalST_open`,
  `no_finalMT_thread`, `no_finalMT_child`, `no_commit_thread`,
  `no_commit_child`): no `finalST` with `tid`'s release open; no
  `finalMT` or `commit` labelled `tid` with `tid'`'s release open, nor of
  another child than the open release's.
- **The final add at `-1` with no release open** (`no_final_unopened`):
  the box's two held references dropped (`drop₁`, `drop₂`, `-3` to `-1`),
  the merged `scanFinal` (`scanFinal₁`) has no label. Given a fresh
  thread it is `check` then `finalMT` (`final_split`,
  `DelStepAt.of_scanFinal_band`).
- **The frozen no-write retest with a release open** (`no_retest`): from
  `tid`'s release open, an increment of the box by `N` (`incEnv`) takes
  its count to `LEAN_RC_STICKY_DROP` (`incRefN_N`, through
  `incRefHugeMt_sub`); the merged `scanLive` there (`retest`), the count
  not written and the release closed, has no label.
- **An open release on these runs** (`recordOK_t₁c`, `recordOK_e₁`): at
  both states with `tid`'s release open, the call's run satisfies
  `RecordOKAt`: the release `tid`'s, its child the active slot's, the
  child's count in `(LEAN_RC_STUCK_ST, 0)`. These are facts of the two
  states; `SeqRD.recordJ` proves it at the end of `SeqRD` runs, under
  the premises stated for the synthetic pre-states below.
- **Synthetic pre-states** (`no_abort`, `no_free_open`, `no_pop_open`):
  built by hand, the merged `scanAbort` with the box freed (`abortA`),
  the merged `free` (`freeF`) and `pop` (`popP`) with a release open,
  none with a label. None is a `RecordOKAt` state (`not_okA` by
  `RecordOKAt.noAbort`, `not_okF` by `RecordOKAt.noFreeOpen`, `not_okP`
  by `RecordOKAt.noPopOpen`), so none is the call's run at the end of a
  `SeqRD` run in its deletion (`SeqRD.recordJ`, given `RecordJ` at the
  run's first cut, nothing at a release phase, and the global invariant
  and the deletions' shape at each cut an `OwnDelStart` can leave). The
  frozen no-write retest's pre-state, by contrast, is reached here by
  steps (`incEnv`); its merged step has no label (`no_retest`), so it is
  no edge of the call's `SeqRD` loop.
-/

namespace LeanObjectModelTests.OwnDelMatrix

open LeanObjectModel
open LeanObjectModelTests.RelySteps (P box V₀ held₀ s₀ setRcBytes setRcBytes_at setRcBytes_writes)
open LeanObjectModelTests.RelySteps.PausedDeletion (held₁ W₂ t₁ wf₂ upd₂ inv₂)
open LeanObjectModelTests.OwnDel (tid t₁c t₁_dels checkAt startAt)

private abbrev A : AddrProfile := .aarch64_va48

/-- The run's state at the start, as `RelySteps` takes it: the start's
discipline. -/
theorem inv₁ {rd : ByteReader} (hV : V₀.WF A rd) : (t₁ rd).g.Inv :=
  (LeanObjectModelTests.RelySteps.PausedDeletion.start rd hV).inv
    (LeanObjectModelTests.RelySteps.discipline₀ rd).inv (.empty rfl rfl)

/-! ## A test at another thread -/

/-- Another thread than `tid`. -/
abbrev tid' : Nat := 3

/-- After the test at `tid'`: the release of the box open for `tid'`. -/
def t₁t (rd : ByteReader) : GState :=
  { (t₁ rd).g with dels := [⟨some (0x400, 0), [], some (tid', 0x40)⟩] }

/-- The merged test at `tid'`. -/
theorem scanCheck' (rd : ByteReader) (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (t₁ rd).g (t₁t rd) :=
  .scanCheck (i := 0) (a := 0x400) (k := 0) (w := 0x40) (t := tid') (r := ⟨some (0x400, 0), [], none⟩)
    (o := P) (ow := box (-3)) rfl rfl rfl rfl (by decide) ((hV.1.objAt rfl).delScanRead 0) rfl
    (hV.countWordAt rfl) (by decide) (by decide) (by decide)
    (by simp [t₁, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl rfl rfl rfl

/-- The same transition, labelled at `tid'`. -/
theorem checkAt' (rd : ByteReader) (hV : V₀.WF A rd) :
    DelStepAt A (.check 0 tid' 0x400 0 0x40 (-3)) (fun _ => 0) (t₁ rd).g (t₁t rd) :=
  .check (i := 0) (tid := tid') (w := 0x40) (rc := -3) (r := ⟨some (0x400, 0), [], none⟩) (o := P)
    (ow := box (-3)) rfl rfl rfl rfl (by decide)
    ((hV.1.objAt rfl).delScanRead 0) rfl (hV.countWordAt rfl) (by decide) ⟨box (-3), rfl, rfl⟩
    (by decide) (by decide) (by decide) (by simp [t₁, GState.releasers, DelRun.releaser?])
    rfl rfl rfl rfl rfl rfl rfl

/-- **A test at another thread is not `tid`'s**: no `check` labelled
`tid` takes the start's state to the one with `tid'`'s release open. -/
theorem no_check_tid (rd : ByteReader) (i a k w : Nat) (rc : Int) (c : Nat → Nat) :
    ¬ DelStepAt A (.check i tid a k w rc) c (t₁ rd).g (t₁t rd) := by
  intro h
  cases h with
  | check hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr
    simp [t₁t, t₁] at hdl
    exact absurd hdl.1 (by decide)

/-! ## Fixed labels with a release open -/

/-- The state after `tid`'s test has one run, at `0`, `tid`'s release of
the box open. -/
theorem t₁c_dels (rd : ByteReader) {i : Nat} {r : DelRun} (h : (t₁c rd).g.dels[i]? = some r) :
    i = 0 ∧ r = ⟨some (0x400, 0), [], some (tid, 0x40)⟩ := by
  rcases i with _ | i
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [t₁c, t₁] at h

/-- The state after `tid'`'s test has one run, at `0`, `tid'`'s release
of the box open. -/
theorem t₁t_dels (rd : ByteReader) {i : Nat} {r : DelRun} (h : (t₁t rd).dels[i]? = some r) :
    i = 0 ∧ r = ⟨some (0x400, 0), [], some (tid', 0x40)⟩ := by
  rcases i with _ | i
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [t₁t, t₁] at h

/-- **No single-threaded final drop with a release open.** -/
theorem no_finalST_open (rd : ByteReader) (i t a k w : Nat) (c : Nat → Nat) (s' : GState) :
    ¬ DelStepAt A (.finalST i t a k w) c (t₁c rd).g s' := by
  intro h
  cases h with
  | finalST hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel

/-- **No final add at `tid` with another thread's release open.** -/
theorem no_finalMT_thread (rd : ByteReader) (i a k w : Nat) (c : Nat → Nat) (s' : GState) :
    ¬ DelStepAt A (.finalMT i tid a k w) c (t₁t rd) s' := by
  intro h
  cases h with
  | finalMT hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁t_dels rd hr; cases hrel

/-- **No final add of another child than the open release's.** -/
theorem no_finalMT_child (rd : ByteReader) (i t a k w : Nat) (hw : w ≠ 0x40) (c : Nat → Nat)
    (s' : GState) : ¬ DelStepAt A (.finalMT i t a k w) c (t₁c rd).g s' := by
  intro h
  cases h with
  | finalMT hr _ hrel =>
    obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel; exact hw rfl

/-- **No add at `tid` with another thread's release open.** -/
theorem no_commit_thread (rd : ByteReader) (i a k w : Nat) (c : Nat → Nat) (s' : GState) :
    ¬ DelStepAt A (.commit i tid a k w) c (t₁t rd) s' := by
  intro h
  cases h with
  | commit hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁t_dels rd hr; cases hrel

/-- **No add of another child than the open release's.** -/
theorem no_commit_child (rd : ByteReader) (i t a k w : Nat) (hw : w ≠ 0x40) (c : Nat → Nat)
    (s' : GState) : ¬ DelStepAt A (.commit i t a k w) c (t₁c rd).g s' := by
  intro h
  cases h with
  | commit hr _ hrel =>
    obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel; exact hw rfl

/-! ## The final add at `-1` with no release open

The box's two held references dropped by primitive steps (`EnvPrim`,
`-3` to `-2` to `-1`), the record not open: the merged `scanFinal` at `-1`
takes the check and the add in one step. -/

/-- The bytes with the box's link null. -/
def setLink (rd : ByteReader) : ByteReader := fun x =>
  if 0x40 ≤ x ∧ x < 0x46 then (leBytes 6 0)[x - 0x40]? else rd x

theorem setLink_at (rd : ByteReader) : LinkAt (setLink rd) 0x40 0 := by
  intro i hi
  have hi' : i < 6 := by simpa using hi
  simp only [setLink, show 0x40 ≤ 0x40 + i ∧ 0x40 + i < 0x46 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hi

theorem setLink_writes (rd : ByteReader) : WritesOnly rd (setLink rd) 0x40 6 := by
  intro x hx
  simp only [setLink]
  split
  · omega
  · rfl

/-- The box at `-1`. -/
def X₁ : AllocView := { W₂ with heap := W₂.heap.setRc 0x40 ((fun _ => (-1 : Int)) (box (-2)).1.rc) }

/-- After the first drop: the box at `-2`, one reference fewer. -/
def d₁ (rd : ByteReader) : GState :=
  { (t₁ rd).g with V := W₂, rd := setRcBytes rd (-2), held := fun c => held₁ c - single 0x40 c }

/-- After the second drop: the box at `-1`, held by no thread. -/
def d₂ (rd : ByteReader) : GState :=
  { (t₁ rd).g with
    V := X₁
    rd := setRcBytes (setRcBytes rd (-2)) (-1)
    held := fun c => (held₁ c - single 0x40 c) - single 0x40 c }

/-- After the merged final add: the box pushed, `P`'s field `stale`. -/
def d₃ (rd : ByteReader) : GState :=
  { d₂ rd with
    rd := setLink (setRcBytes (setRcBytes rd (-2)) (-1))
    L := [.stale 0x400 0x40]
    D := [0x40, 0x400]
    dels := [⟨some (0x400, 1), [0x40], none⟩] }

theorem upd₃ (rd : ByteReader) :
    RcUpdate (fun _ => (-1 : Int)) 0x40 W₂ (setRcBytes rd (-2)) X₁ (setRcBytes (setRcBytes rd (-2)) (-1)) :=
  ⟨box (-2), rfl, rfl, setRcBytes_writes _ _, setRcBytes_at _ _⟩

theorem wfX₁ {rd : ByteReader} (hV : V₀.WF A rd) : X₁.WF A (setRcBytes (setRcBytes rd (-2)) (-1)) :=
  (wf₂ hV).rcUpdate (upd₃ rd) fun _ _ => by decide

/-- The first drop (`-3` to `-2`). -/
theorem drop₁ {rd : ByteReader} (hV : V₀.WF A rd) :
    EnvPrim A (single 0x40) (fun _ => 0) (t₁ rd).g (d₁ rd) := by
  have hD : DecRefLive 0x40 V₀ rd (.ok (W₂, setRcBytes rd (-2))) := ⟨box (-3), -2, rfl, by decide, upd₂ rd⟩
  have hp := Prim.decRefLive (A := A) (s := (t₁ rd).g) (a := 0x40) (o := box (-3)) (show 1 ≤ held₁ 0x40 by decide) rfl
    (show decRef (box (-3)).1.rc = some (-2) by decide) (hV.countWordAt rfl) hD
  have hL : ((t₁ rd).g.L ++ if (rawCount (box (-3)).1.rc).isSome ∧ (-2 : Int) = (box (-3)).1.rc then
      [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  obtain ⟨o, rc', ho, hdec, hG⟩ := GlobalInv.decRefLive (inv₁ hV) (show 1 ≤ held₁ 0x40 by decide) hD
  obtain rfl : box (-3) = o := Option.some.inj ((rfl : V₀.heap 0x40 = some (box (-3))).symm.trans ho)
  have e : decRef (box (-3)).1.rc = some (-2) := by decide
  rw [e] at hdec; cases hdec
  rw [hL] at hG
  exact ⟨hp, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩

/-- The second drop (`-2` to `-1`). -/
theorem drop₂ {rd : ByteReader} (hV : V₀.WF A rd) :
    EnvPrim A (single 0x40) (fun _ => 0) (d₁ rd) (d₂ rd) := by
  have hD : DecRefLive 0x40 W₂ (setRcBytes rd (-2)) (.ok (X₁, setRcBytes (setRcBytes rd (-2)) (-1))) :=
    ⟨box (-2), -1, rfl, by decide, upd₃ rd⟩
  have hp := Prim.decRefLive (A := A) (s := d₁ rd) (a := 0x40) (o := box (-2))
    (show 1 ≤ held₁ 0x40 - single 0x40 0x40 by decide) rfl
    (show decRef (box (-2)).1.rc = some (-1) by decide) ((wf₂ hV).countWordAt rfl) hD
  have hL : ((d₁ rd).L ++ if (rawCount (box (-2)).1.rc).isSome ∧ (-1 : Int) = (box (-2)).1.rc then
      [InFlight.skippedDrop 0x40] else []) = [] := by
    show ([] : List InFlight) ++ _ = []; decide
  rw [hL] at hp
  obtain ⟨o, rc', ho, hdec, hG⟩ := GlobalInv.decRefLive (drop₁ hV).inv
    (show 1 ≤ held₁ 0x40 - single 0x40 0x40 by decide) hD
  obtain rfl : box (-2) = o := Option.some.inj ((rfl : W₂.heap 0x40 = some (box (-2))).symm.trans ho)
  have e : decRef (box (-2)).1.rc = some (-1) := by decide
  rw [e] at hdec; cases hdec
  rw [hL] at hG
  exact ⟨hp, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩

/-- The box's top header bytes, which `set_next` reads, kept by the link. -/
theorem highD {rd : ByteReader} (hV : V₀.WF A rd) :
    ∀ j < 2, (setRcBytes (setRcBytes rd (-2)) (-1) (0x40 + Layout.offOther + j)).isSome := fun j hj =>
  ((wfX₁ hV).1.objAt (show X₁.heap 0x40 = some (box (-1)) from rfl)).topBytes j (by simpa using hj) ▸ rfl

theorem highDLink {rd : ByteReader} (hV : V₀.WF A rd) :
    ∀ j < 2, (setLink (setRcBytes (setRcBytes rd (-2)) (-1)) (0x40 + Layout.offOther + j)).isSome :=
  fun j hj => by
    have h := highD hV j hj
    simp only [Layout.offOther] at h ⊢
    unfold setLink
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (64 ≤ 64 + 6 + j ∧ 64 + 6 + j < 70) by omega))]
    exact h

/-- The merged final add at `-1`, no record open. -/
theorem scanFinal₁ {rd : ByteReader} (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (d₂ rd) (d₃ rd) :=
  .scanFinal (i := 0) (a := 0x400) (k := 0) (w := 0x40) (r := ⟨some (0x400, 0), [], none⟩) (o := P)
    (ow := box (-1)) rfl rfl rfl (by decide) (((wfX₁ hV).1.objAt rfl).delScanRead 0) rfl
    ((wfX₁ hV).countWordAt rfl) (by decide) (show held₁ 0x40 - single 0x40 0x40 - single 0x40 0x40 = 0 by decide)
    (fun _ h => by cases h) (fun _ => rfl) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨16, List.mem_cons_of_mem _ List.mem_cons_self⟩ (by unfold Packable; decide) rfl
    (setLink_writes _) (setLink_at _) rfl rfl rfl rfl (highD hV) rfl

/-- **The final add at `-1` with no release open has no label.** -/
theorem no_final_unopened (rd : ByteReader) (act : DelAct) (c : Nat → Nat) :
    ¬ DelStepAt A act c (d₂ rd) (d₃ rd) := by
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
  | skip hr ha _ ho hw _ _ _ _ hobs _ hband =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha
    cases ho
    have hw' : ([0x40] : List Nat)[0]? = some _ := hw
    cases hw'
    obtain ⟨ow', hwo', e⟩ := hobs
    cases hwo'; subst e
    exact absurd hband (by decide)
  | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL => cases hL
  | commit hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases hrel
  | finalMT hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases hrel
  | free hr ha _ ho hk =>
    obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha; cases ho
    exact absurd hk (by decide)
  | pop hr ha => obtain ⟨rfl, rfl⟩ := t₁_dels rd hr; cases ha
  | finish hr => cases (t₁_dels rd hr).2

/-- **The final add at `-1`, split** (`DelStepAt.of_scanFinal_band`): the
merged pair `no_final_unopened` finds no label for is `check` at `tid`
(the test at `-1`, the record opened) then `finalMT`, ending at the merged
post-state. -/
theorem final_split {rd : ByteReader} (hV : V₀.WF A rd) :
    ∃ s₁, DelStepAt A (.check 0 tid 0x400 0 0x40 (-1)) (fun _ => 0) (d₂ rd) s₁ ∧
      DelStepAt A (.finalMT 0 tid 0x400 0 0x40) (fun _ => 0) s₁ (d₃ rd) :=
  ⟨_, DelStepAt.of_scanFinal_band (r := ⟨some (0x400, 0), [], none⟩) (o := P) (ow := box (-1))
    (by decide) (by simp [d₂, t₁, GState.releasers, DelRun.releaser?]) rfl rfl rfl rfl (by decide)
    (((wfX₁ hV).1.objAt rfl).delScanRead 0) rfl ((wfX₁ hV).countWordAt rfl)
    (show held₁ 0x40 - single 0x40 0x40 - single 0x40 0x40 = 0 by decide)
    (fun _ h => by cases h) (fun _ => rfl) (fun _ _ => ⟨nofun, nofun⟩)
    ⟨16, List.mem_cons_of_mem _ List.mem_cons_self⟩ (by unfold Packable; decide) rfl
    (setLink_writes _) (setLink_at _) rfl rfl rfl rfl (highD hV) rfl rfl⟩

/-! ## The frozen no-write retest with a release open

From the state after `tid`'s test (the release of the box open), an
increment of the box by `N` (`EnvPrim`, one `lean_inc_ref_n`
through `lean_inc_ref_huge_n`'s chunks) takes its count from `-3` to
`LEAN_RC_STICKY_DROP` exactly. The merged `scanLive` there is the drop's
retest at a count the drop does not write (`decRef` leaves it), the
release closed. -/

/-- `lean_inc_ref_huge_n`'s chunks on a shared count that stays above
`LEAN_RC_STICKY` subtract the whole increment. -/
theorem incRefHugeMt_sub (n : Nat) (rc : Int) (h0 : rc < 0) (hs : Layout.rcSticky < rc - n) :
    incRefHugeMt rc n = rc - n := by
  have hS : Layout.rcSticky = -2147483648 + 268435456 := rfl
  have hM : Layout.rcIncMax = 65536 := rfl
  rw [incRefHugeMt]
  split
  · rename_i hc
    have hm : min n Layout.rcIncMax ≤ n := Nat.min_le_left _ _
    have hm0 : 0 < min n Layout.rcIncMax := by rw [hM]; omega
    have hw : wrap32 (rc - (min n Layout.rcIncMax : Nat)) = rc - (min n Layout.rcIncMax : Nat) := by
      unfold wrap32
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    simp only
    rw [hw, incRefHugeMt_sub (n - min n Layout.rcIncMax) _ (by omega) (by omega)]
    omega
  · rename_i hc
    by_cases hn : n = 0
    · subst hn; simp
    · exfalso; apply hc
      refine ⟨by omega, ?_⟩
      simp only [isUnstuckMt, Bool.and_eq_true, decide_eq_true_eq]
      omega
termination_by n
decreasing_by
  have : Layout.rcIncMax = 65536 := rfl
  omega

/-- The increment: from `-3` to `LEAN_RC_STICKY_DROP`. -/
abbrev N : Nat := 0x5FFFFFFD

theorem incRefN_N : incRefN (-3) N = -0x60000000 := by
  unfold incRefN incRefHugeN
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide)), ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
    incRefHugeMt_sub N (-3) (by decide) (by decide)]
  decide

theorem incSkipped_N : incSkipped (box (-3)).1.rc N = 0 := by
  show incSkipped (-3) N = 0
  unfold incSkipped
  rw [incRefN_N]
  decide

/-- The box at `LEAN_RC_STICKY_DROP`. -/
def Y : AllocView := { V₀ with heap := V₀.heap.setRc 0x40 (-0x60000000) }

theorem incY (rd : ByteReader) :
    IncRefN 0x40 N V₀ rd (.ok (Y, setRcBytes rd (-0x60000000))) := by
  refine ⟨box (-3), rfl, ?_, setRcBytes_writes _ _, ?_⟩
  · show Y = { V₀ with heap := V₀.heap.setRc 0x40 (incRefN (-3) N) }
    rw [incRefN_N]; rfl
  · show BytesAt _ _ (rcBytes (incRefN (-3) N))
    rw [incRefN_N]; exact setRcBytes_at _ _

theorem wfY {rd : ByteReader} (hV : V₀.WF A rd) : Y.WF A (setRcBytes rd (-0x60000000)) :=
  hV.rcUpdate (f := fun rc => incRefN rc N) (incY rd) fun _ hr => incRefN_range N hr

/-- After the increment: the box at `LEAN_RC_STICKY_DROP`, `tid`'s release
of it still open. -/
def e₁ (rd : ByteReader) : GState :=
  { (t₁c rd).g with
    V := Y
    rd := setRcBytes rd (-0x60000000)
    held := fun c => held₁ c + if c = 0x40 then N else 0 }

/-- After the merged retest: the count as it is, the drop's skip and
`P`'s field recorded, the release closed. -/
def e₂ (rd : ByteReader) : GState :=
  { e₁ rd with
    L := [.skippedDrop 0x40, .stale 0x400 0x40]
    dels := [⟨some (0x400, 1), [], none⟩] }

/-- The increment. -/
theorem incEnv {rd : ByteReader} (hV : V₀.WF A rd) :
    EnvPrim A (fun _ => 0) (fun q => if q = 0x40 then N else 0) (t₁c rd).g (e₁ rd) := by
  have hr : ∀ o, V₀.heap 0x40 = some o → RcRange o.1.rc := fun o h => by
    cases h; simp [RcRange, LeanObjectModelTests.RelySteps.box, Layout.intMin, Layout.intMax]
  have hp := Prim.incRefN (A := A) (s := (t₁c rd).g) (o := box (-3))
    (show (0x40 : Nat) ∉ [0x400] by decide) rfl (hr _ rfl) (hV.countWordAt rfl)
    (hV.incCountApart 0x40) (by decide) (incY rd)
  rw [incSkipped_N] at hp
  obtain ⟨o, ho, hG⟩ := GlobalInv.incRefN (inv₁ hV) (show (0x40 : Nat) ∉ [0x400] by decide) hr (incY rd)
  obtain rfl : box (-3) = o := Option.some.inj ((rfl : V₀.heap 0x40 = some (box (-3))).symm.trans ho)
  rw [incSkipped_N] at hG
  exact ⟨hp, rfl, rfl, hG, rfl, rfl, rfl, rfl, rfl⟩

/-- The merged retest at `LEAN_RC_STICKY_DROP`, the release open. -/
theorem retest {rd : ByteReader} (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (e₁ rd) (e₂ rd) :=
  .scanLive (i := 0) (a := 0x400) (k := 0) (w := 0x40) (r := ⟨some (0x400, 0), [], some (tid, 0x40)⟩)
    (o := P) (ow := box (-0x60000000)) (rc' := -0x60000000) rfl rfl rfl (by decide)
    (((wfY hV).1.objAt rfl).delScanRead 0) rfl ((wfY hV).countWordAt rfl) (by decide)
    (RcUpdate.self (ow := box (-0x60000000)) rfl ((wfY hV).countWordAt rfl)) rfl rfl
    (show [InFlight.skippedDrop 0x40, .stale 0x400 0x40] = ([] ++ if (rawCount (box (-0x60000000)).1.rc).isSome ∧
      (-0x60000000 : Int) = (box (-0x60000000)).1.rc then [.skippedDrop 0x40] else []) ++
        [.stale 0x400 0x40] by decide) rfl rfl

/-- **The frozen no-write retest with a release open has no label.** -/
theorem no_retest (rd : ByteReader) (act : DelAct) (c : Nat → Nat) :
    ¬ DelStepAt A act c (e₁ rd) (e₂ rd) := by
  intro h
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl => cases hdl
  | plainLive hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | finalST hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | skip hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | check hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | commit _ _ _ _ _ _ _ _ _ _ _ _ _ hL => cases hL
  | finalMT hr ha _ ho hw _ hwo _ h1 =>
    obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases ha
    cases ho
    have hw' : ([0x40] : List Nat)[0]? = some _ := hw
    cases hw'; cases hwo; exact absurd h1 (by decide)
  | free hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | pop hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | finish hr => cases (t₁c_dels rd hr).2

/-! ## What an open release is on these runs

On the two states above with `tid`'s release open (after its test, and
after the increment), the call's run satisfies `RecordOKAt`: the release
is `tid`'s, its child the active slot's, the child's count in
`(LEAN_RC_STUCK_ST, 0)`. These two are facts of the states;
`SeqRD.recordJ` proves it at the end of a `SeqRD` run in the call's
deletion under two premises (stated with the synthetic pre-states below;
`tests/LeanObjectModelTests/DelRecord.lean` reaches such cuts). -/

theorem recordOK_t₁c (rd : ByteReader) : RecordOKAt tid 0 (t₁c rd).g := by
  intro r hr t w hrel
  obtain ⟨-, rfl⟩ := t₁c_dels rd hr
  cases hrel
  exact ⟨rfl, 0x400, 0, P, rfl, rfl, by decide, ⟨box (-3), rfl, by decide, by decide⟩⟩

theorem recordOK_e₁ (rd : ByteReader) : RecordOKAt tid 0 (e₁ rd) := by
  intro r hr t w hrel
  obtain ⟨-, rfl⟩ := t₁c_dels rd hr
  cases hrel
  exact ⟨rfl, 0x400, 0, P, rfl, rfl, by decide, ⟨box (-0x60000000), rfl, by decide, by decide⟩⟩

/-! ## Synthetic pre-states: merged steps with a release open that no label takes

Each pre-state below is built by hand, not reached by steps from the
discipline's state, and none satisfies `RecordOKAt` at the call's run:
`scanAbort`'s premise contradicts it (`RecordOKAt.noAbort`, `not_okA`),
as do `free` with the release open (`RecordOKAt.noFreeOpen`, `not_okF`)
and `pop` with it open (`RecordOKAt.noPopOpen`, `not_okP`). `SeqRD.recordJ`
proves `RecordOKAt` at the end of a `SeqRD` run in the call's deletion,
other threads' steps included, given `RecordJ` at the run's first cut
(nothing at a release phase) and the global invariant and the deletions'
shape at each cut an `OwnDelStart` can leave; so these pre-states are not
the call's run at the end of such a run. The frozen no-write retest's
pre-state above is reached by steps (`incEnv`), and its merged step has
no label (`no_retest`). -/

/-- `tid`'s release of the box open, the box freed. -/
def sA (rd : ByteReader) : GState :=
  { (t₁ rd).g with
    V := V₀.freeObj 0x40
    dels := [⟨some (0x400, 0), [], some (tid, 0x40)⟩] }

/-- The release closed, nothing else changed. -/
def sA' (rd : ByteReader) : GState := { (t₁ rd).g with V := V₀.freeObj 0x40 }

/-- The merged abort: the box has no count in `(LEAN_RC_STUCK_ST, 0)`. -/
theorem abortA (rd : ByteReader) : DelStep A (fun _ => 0) (sA rd) (sA' rd) :=
  .scanAbort (i := 0) (t := tid) (w := 0x40) (r := ⟨some (0x400, 0), [], some (tid, 0x40)⟩) rfl rfl
    (fun _ h => by simp [sA, AllocView.freeObj, LeanHeap.erase] at h) rfl rfl rfl rfl rfl rfl rfl

/-- **The abort has no label.** -/
theorem no_abort (rd : ByteReader) : ¬ ∃ act c, DelStepAt A act c (sA rd) (sA' rd) := by
  rintro ⟨act, c, h⟩
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl => cases hdl
  | plainLive hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | finalST hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | skip hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | check hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | commit hr ha _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases ha; simp [sA, sA', t₁] at hdl
  | finalMT hr ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl =>
    obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases ha; simp [sA, sA', t₁] at hdl
  | free hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | pop hr _ hrel => obtain ⟨rfl, rfl⟩ := t₁c_dels rd hr; cases hrel
  | finish hr => cases (t₁c_dels rd hr).2

/-- **The pre-state is no `RecordOKAt` state**: the box freed, the abort's
premise holds (`RecordOKAt.noAbort`). -/
theorem not_okA (rd : ByteReader) : ¬ RecordOKAt tid 0 (sA rd) := fun hok =>
  hok.noAbort (r := ⟨some (0x400, 0), [], some (tid, 0x40)⟩) rfl rfl
    (fun _ h => by simp [sA, AllocView.freeObj, LeanHeap.erase] at h)

open LeanObjectModelTests.RelySteps.PausedDeletion (t₃ t₄ wf₃ L₃) in
/-- `P`'s every slot dropped, `tid`'s release of the box open. -/
def sF (rd : ByteReader) : GState :=
  { (t₃ rd).g with dels := [⟨some (0x400, 1), [], some (tid, 0x40)⟩] }

theorem sF_dels (rd : ByteReader) {i : Nat} {r : DelRun} (h : (sF rd).dels[i]? = some r) :
    i = 0 ∧ r = ⟨some (0x400, 1), [], some (tid, 0x40)⟩ := by
  rcases i with _ | i
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [sF] at h

open LeanObjectModelTests.RelySteps.PausedDeletion (t₃ t₄ wf₃ L₃) in
/-- The merged free with the release open: `P` freed, the release gone
with the run's object. -/
theorem freeF (rd : ByteReader) (hV : V₀.WF A rd) : DelStep A (fun _ => 0) (sF rd) (t₄ rd).g :=
  .free (i := 0) (a := 0x400) (k := 1) (r := ⟨some (0x400, 1), [], some (tid, 0x40)⟩) (o := P)
    rfl rfl rfl rfl (((wf₃ hV).1.objAt rfl).delFreeRead 1)
    ⟨16, List.mem_cons_self⟩ ⟨P, 16, rfl, List.mem_cons_self, rfl, fun _ _ => rfl⟩ rfl
    (show ([] : List Nat) = [0x400].erase 0x400 by decide)
    (show ([] : List InFlight) = L₃.filter (fun x => x.src ≠ some 0x400) by decide) rfl rfl

open LeanObjectModelTests.RelySteps.PausedDeletion (t₄) in
/-- **The free with a release open has no label.** -/
theorem no_free_open (rd : ByteReader) : ¬ ∃ act c, DelStepAt A act c (sF rd) (t₄ rd).g := by
  rintro ⟨act, c, h⟩
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl => cases hdl
  | plainLive hr _ hrel => obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases hrel
  | finalST hr _ hrel => obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases hrel
  | skip hr _ hrel => obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases hrel
  | check hr _ hrel => obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases hrel
  | commit hr ha _ ho hw =>
    obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases ha; cases ho
    have hw' : ([0x40] : List Nat)[1]? = some _ := hw
    cases hw'
  | finalMT hr ha _ ho hw =>
    obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases ha; cases ho
    have hw' : ([0x40] : List Nat)[1]? = some _ := hw
    cases hw'
  | free hr _ hrel => obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases hrel
  | pop hr _ hrel => obtain ⟨rfl, rfl⟩ := sF_dels rd hr; cases hrel
  | finish hr => cases (sF_dels rd hr).2

open LeanObjectModelTests.RelySteps.PausedDeletion (t₃) in
/-- **The pre-state is no `RecordOKAt` state**: the active slot is `P`'s
end, `free`'s premise (`RecordOKAt.noFreeOpen`). -/
theorem not_okF (rd : ByteReader) : ¬ RecordOKAt tid 0 (sF rd) := fun hok =>
  hok.noFreeOpen (r := ⟨some (0x400, 1), [], some (tid, 0x40)⟩) rfl rfl rfl
    (show (t₃ rd).g.V.heap 0x400 = some P from rfl) (by decide)

open LeanObjectModelTests.RelySteps.PushPop (u₃) in
/-- `PushPop`'s state before its pop, `tid`'s release of the queued `C`
open. -/
def sP (rd : ByteReader) : GState :=
  { (u₃ rd).g with dels := [⟨none, [0x80], some (tid, 0x80)⟩] }

theorem sP_dels (rd : ByteReader) {i : Nat} {r : DelRun} (h : (sP rd).dels[i]? = some r) :
    i = 0 ∧ r = ⟨none, [0x80], some (tid, 0x80)⟩ := by
  rcases i with _ | i
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [sP] at h

open LeanObjectModelTests.RelySteps.PushPop (u₄ V highLink) in
/-- The merged pop with the release open, the release closed. -/
theorem popP (rd : ByteReader) (hV : V.WF A rd) : DelStep A (fun _ => 0) (sP rd) (u₄ rd).g :=
  .pop (i := 0) (t := 0x80) (rest := []) (r := ⟨none, [0x80], some (tid, 0x80)⟩) rfl rfl rfl
    (LeanObjectModelTests.RelySteps.PushPop.setLink_at rd) rfl rfl rfl rfl rfl rfl (highLink hV) rfl

open LeanObjectModelTests.RelySteps.PushPop (u₄) in
/-- **The pop with a release open has no label.** -/
theorem no_pop_open (rd : ByteReader) : ¬ ∃ act c, DelStepAt A act c (sP rd) (u₄ rd).g := by
  rintro ⟨act, c, h⟩
  cases h with
  | start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdl => cases hdl
  | plainLive hr _ hrel => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases hrel
  | finalST hr _ hrel => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases hrel
  | skip hr _ hrel => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases hrel
  | check hr _ hrel => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases hrel
  | commit hr ha => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases ha
  | finalMT hr ha => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases ha
  | free hr _ hrel => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases hrel
  | pop hr _ hrel => obtain ⟨rfl, rfl⟩ := sP_dels rd hr; cases hrel
  | finish hr => cases (sP_dels rd hr).2

/-- **The pre-state is no `RecordOKAt` state**: nothing active, `pop`'s
premise (`RecordOKAt.noPopOpen`). -/
theorem not_okP (rd : ByteReader) : ¬ RecordOKAt tid 0 (sP rd) := fun hok =>
  hok.noPopOpen (r := ⟨none, [0x80], some (tid, 0x80)⟩) rfl rfl rfl

end LeanObjectModelTests.OwnDelMatrix
