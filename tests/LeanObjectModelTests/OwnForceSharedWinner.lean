/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.CallRules

/-!
# The winner's forcing of a shared thunk, on a small heap

Non-vacuity of `ThunkForceShared.winnerRun` and `ThunkForceShared.ownRun`,
every premise discharged on a concrete heap and bytes, with interference
on the thunk's count:
- a multi-threaded unforced thunk `T` (`0x40`, count `-2`: one reference
  the caller's frame's, one another thread's), its multi-threaded closure
  `F` (`0x80`, count `-2`: the thunk's edge and another thread's
  reference, as `lean_mark_mt` of `T` leaves it), capturing a
  multi-threaded `K` (`0x100`, count `-1`, the closure's edge), whose
  code returns its capture;
- a discipline protecting nothing, `T` then protected by
  `Discipline.protect`;
- another thread's `lean_inc_ref` of `T` (`-2` to `-3`) and its
  `lean_dec_ref` (`-3` to `-2`), both `OtherStep`s on the protected `T`
  (protection does not freeze the count), from any state of the
  discipline holding `T` so (`incDecLoop`), returning to it;
- the winner's run (`winnerRun`): the claim (`OwnStepM.thunkClaimShared`),
  the other thread's increment and drop of `T`, the application of `F`
  (`ApplyAux.nestRun`, `F` not exclusive: `K` incremented, `F` dropped to
  `-1`, `K` returned), and the publication of `K`
  (`OwnStepM.thunkValueShared`); `T` ends forced to `K` at count `-2`,
  `F` live at `-1`, the call holding what it held;
- the same forcing from the closure's contract (`ownRun`, no marking: `K`
  is multi-threaded), whose winner outcome (`Outcome`) still holds with
  the other thread's increment and drop of `T` in front of the run;
  the same from `ownRunPrivate`, the marking derived from `K`'s privacy;
- the guards of the publication: a scalar result publishes nothing
  (`winnerRun`'s `hpub` asks only of a heap result); a published
  reference to an unshared object fails `OwnStepM.thunk`'s publication
  premise; so does a shared one whose owned graph reaches an unshared
  object (`hpub` asks of the whole graph).
-/

namespace LeanObjectModelTests.OwnForceSharedWinner

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv

private abbrev A : AddrProfile := .aarch64_va48

/-! ## Another thread's increment of a multi-threaded object -/

/-- **Another thread's `lean_inc_ref` of a shared object it holds**, as
an `OtherStep`, from a laid-out state of the discipline with well-formed
tokens (the increment's counterpart of `OtherStep.releaseLive`): the
object's count word is readable (the call or its caller holds it) and
apart from every token's block; the thread holds a reference to it
beyond the call's, the caller's and the parked ones; no marking reserves
it. -/
theorem otherIncShared {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState}
    (hd : Discipline Q hf s) (hl : s.Laid A hf) (ht : s.g.TokensOK) {a : Nat} {o : Obj}
    {V' : AllocView} {rd' : ByteReader}
    (ha : s.mine a + hf a + s.g.parkedHeld a + s.g.L.count (.incPending a) < s.g.held a) (hres : ¬ s.g.Reserved a)
    (ho : s.g.V.heap a = some o) (hr : RcRange o.1.rc) (hsh : isUnshared o.1.rc = false)
    (hvis : 0 < s.mine a + hf a) (hinc : IncRefN a 1 s.g.V s.g.rd (.ok (V', rd'))) :
    OtherStep A [] Q hf (fun _ => 0) (fun q => if q = a then 1 else 0) s
      ⟨⟨V', rd', fun q => s.g.held q + (if q = a then 1 else 0) - 0,
        s.g.L ++ List.replicate (incSkipped o.1.rc 1) (.skippedInc a),
        s.g.D, s.g.dels, s.g.raw, s.g.resv, s.g.marks, s.g.pend⟩, s.mine, s.mineTok, s.hfTok, s.callWin⟩ := by
  have ha1 : 1 ≤ s.g.held a := by omega
  obtain ⟨haD, -⟩ := hd.inv.1.held_live ha1
  have hv : Visible hf s a := .root (.inl hvis)
  have hcw : CountWordAt A s.g.V s.g.rd a :=
    AllocView.LaidOff.countWordAt hl ho fun h => h.elim haD fun hn => hn hv
  have hca := AllocView.LaidOff.countApart hl ho
  have hprim := Prim.incRefN (A := A) (s := s.g) haD ho hr hcw (fun _ _ _ => hca) (by decide) hinc
  obtain ⟨o₁, ho₁, hG⟩ := hd.inv.incRefN haD (fun o' ho' => by rw [ho] at ho'; cases ho'; exact hr) hinc
  rw [ho] at ho₁; cases ho₁
  obtain ⟨o₂, ho₂, hV', hw, -⟩ := hinc
  rw [ho] at ho₂; cases ho₂
  have hheap : ∀ x, x ≠ a → V'.heap x = s.g.V.heap x := fun x hx => by
    rw [hV']; simp [LeanHeap.setRc, hx]
  have hcha : ∀ {g' : GState} {x : Nat}, g'.V = V' → g'.rd = rd' → s.g.Changed g' x → x = a :=
    fun hV hrd hx => GState.Changed.eq_of_writes (n := 4) hl.1 ho
      (by have := (hl.1.2.1 a o ho).2; omega) (by rw [hrd]; exact hw)
      (fun y e => by rw [hV]; exact hheap y e) hx
  have hroot : OtherAccessible hf s a := .root (.inl ha)
  refine ⟨.prim ⟨hprim, rfl, rfl, by simpa [GState.Inv] using hG, rfl, rfl, rfl, rfl, rfl⟩,
    fun q => ?_, fun q => ?_, rfl, fun x hx => ?_, fun x o' y hx hy => ?_,
    fun x ox hx hpos hne => ?_, fun x ox o' y hx hx' hlt _ _ => ?_, rfl, rfl, fun b hb => ?_,
    OtherStep.staleRule_of fun y z _ _ => ?_, fun x hx hch => ?_, fun x hx hx' => absurd hx hx',
    fun w hwr _ => ?_, rfl, .inl rfl, fun op hop y hy oy hoy => ?_, fun _ _ => rfl⟩
  · have := hd.markHeld_le q
    simp only [GState.markHeld] at this ⊢
    omega
  · have := hd.committed q
    simp only [GState.markHeld, GState.pendHeld] at this ⊢
    omega
  · rcases hx with hx | hx
    · obtain rfl := hcha rfl rfl hx; exact .inr (.inl hroot)
    · by_cases e : x = a
      · subst e; exact .inr (.inl hroot)
      · simp [e] at hx
  · by_cases e : x = a
    · subst e
      rw [ho] at hy
      rw [Prim.no_gain hprim ho hx y] at hy
      simp at hy
    · rw [hheap x e] at hx; rw [hx] at hy; simp at hy
  · by_cases e : x = a
    · subst e; rw [ho] at hx; cases hx; rw [hsh] at hpos; cases hpos
    · exact absurd (hcha rfl rfl hne) e
  · rw [Prim.no_gain hprim hx hx' y] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · have hbb : b ∈ s.g.raw ++ s.g.resv := hd.tokens.2 b hb
    have hbp := ht.2.1 b hbb
    refine ⟨rfl, by rw [hV'], fun x h1 h2 => hw x ?_⟩
    rcases hca.2.1 b hbp with h | h <;> omega
  · simp only [List.count_append, List.count_replicate]
    simp
  · have hxa : x ≠ a := fun e => hres (e ▸ hx)
    exfalso
    rcases hch with h | ⟨z, hz⟩ | ⟨h1, h2⟩
    · exact hxa (hcha rfl rfl h)
    · refine hz ?_
      simp only [List.count_append, List.count_replicate]
      simp
    · exact h2 h1
  · -- an edge writer's destination, hidden from the call, is not `a`
    have hwf := hd.pendingEdge.wf w hwr
    have hra : w.dst ≠ a := fun e => hd.pendingEdge.hidden w hwr (e ▸ hv)
    refine ⟨by simp [hra], hwf.notD, hwf.notReserved, fun z => ?_⟩
    simp only [List.count_append, List.count_replicate]
    simp
  · -- a lender's object keeps its body and its `stale` entries; only `a`'s count moves
    refine ⟨?_, fun h => PendingOp.OK.keptAt_notD (hd.pendWF.lender op hop) hy h, fun z => ?_⟩
    · by_cases e : y = a
      · subst e; rw [ho] at hoy; cases hoy
        refine ⟨({ o.1 with rc := incRefN o.1.rc 1 }, o.2), by rw [hV']; simp [LeanHeap.setRc, ho], rfl,
          fun h => ?_, fun _ h => Classical.byContradiction fun hn => incRefN_ne_zero 1 hr hn h⟩
        simp only [h]; decide
      · exact ⟨oy, by rw [hheap y e]; exact hoy, rfl, id, fun _ => id⟩
    · simp only [List.count_append, List.count_replicate]
      simp

/-! ## The heap -/

def tHdr : ObjHdr := ⟨-2, 24, 0, Layout.tagThunk⟩
def T : Obj := (tHdr, .sealed .thunk 24 [0, 0x80])

def fHdr : ObjHdr := ⟨-2, 0, 0, Layout.tagClosure⟩

/-- The closure, multi-threaded (`lean_mark_mt` of `T` marked it), of
arity 2, capturing `K`: two references, `T`'s closure slot and another
thread's. -/
def F : Obj := (fHdr, .closure 0x2000 2 [0x100])

/-- The capture, multi-threaded, its one reference the closure's edge. -/
def K : Obj := (⟨-1, 8, 0, 0⟩, .ctor [] [])

def l : List (Nat × Obj) := [(0x40, T), (0x80, F), (0x100, K)]

def V : AllocView := ⟨.ofList l, [], [(0x40, 24), (0x80, 32), (0x100, 8)]⟩

def rd : ByteReader := readerOf l

/-- The threads' references: two to `T`, the caller's frame's and
another thread's; one to `F`, another thread's. -/
def held : Nat → Nat := heldOf [(0x40, 2), (0x80, 1)]

def caller : Nat → Nat := heldOf [(0x40, 1)]

/-- The protected objects before the forcing: none. -/
def Q₀ : Nat → Prop := fun _ => False

/-- The protected objects of the forcing: `T`, added by `Discipline.protect`. -/
def Q : Nat → Prop := fun a => Q₀ a ∨ a = 0x40

def σ : RunState := ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, fun _ => 0, fun _ => False, fun _ => False, none⟩

theorem wf : V.WF A rd := by
  refine ⟨encodes_readerOf (by decide) (by decide), List.nodup_nil, (fun _ h => nomatch h), by decide,
    fun b hb => ?_, HeapListOK.readerOf_within (by decide)⟩
  have key : ∀ b ∈ V.blocks, ((LeanHeap.ofList l b.1).any fun o => decide (o.extent ≤ b.2)) ∧
      (∀ p ∈ l, p.1 ≠ b.1 → b.1 + b.2 ≤ p.1 ∨ p.1 + p.2.extent ≤ b.1) ∧ ObjAddrOK A b.1 b.2 := by
    decide
  obtain ⟨k1, k2, k3⟩ := key b hb
  unfold AllocView.BlockOK
  refine ⟨?_, fun c oc hc hne => k2 (c, oc) (mem_of_lookup hc) hne, fun q hq => ?_, k3⟩
  · cases hH : LeanHeap.ofList l b.1 with
    | none => rw [hH] at k1; cases k1
    | some o => rw [hH] at k1; exact ⟨o, hH, by simpa using k1⟩
  · simp [V] at hq

theorem caller_le (q : Nat) : caller q ≤ held q := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [caller, heldOf, List.lookup, beq_false_of_ne e]

/-- The discipline protecting nothing. -/
theorem disc₀ : Discipline Q₀ caller σ where
  noCallLoan _ h := by cases h
  inv := show GlobalInv V held [] [] from
    ⟨globalCount_of_check (l := l) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  committed := RunState.committed_of_nil rfl fun q => by
    show 0 + caller q ≤ held q; have := caller_le q; omega
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σ])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => (by cases h), fun _ h => (by rcases h with h | h <;> cases h)⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil rfl fun _ _ => by simp [σ]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- **`T` protected** (`Discipline.protect`): the caller's frame holds it,
its count shared, nothing pending. -/
theorem disc : Discipline Q caller σ :=
  disc₀.protect (by decide) (GState.callIdle_nil rfl) fun o ho => by cases ho; decide

theorem laid : σ.Laid A caller := wf.laid.laidOff

theorem toks : σ.g.TokensOK := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro b hb <;> simp [σ, V] at hb

/-- A code of two arguments returning its first, the capture, with no
step. -/
def kSpec : CodeSpec where
  Pre _ _ _ := True
  Exec args V rd obs
    | .ok (r, V', rd') => obs = ⟨[], none⟩ ∧ args = [r, box 0] ∧ V' = V ∧ rd' = rd
    | .abort => False

def kSpecs : CodeSpecs := fun fn => if fn = 0x2000 then some kSpec else none

/-! ## Another thread's increment and drop of `T` -/

def rcA : Int := incRefN tHdr.rc 1

theorem rcA_eq : rcA = -3 := by decide

theorem OtherStep.target {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' s'' : RunState}
    (h : OtherStep A [] Q hf c p s s') (e : s' = s'') : OtherStep A [] Q hf c p s s'' := e ▸ h

/-- **Another thread's `lean_inc_ref` and then `lean_dec_ref` of `T`**
(`-2` to `-3` and back), from any laid-out state of the discipline with
well-formed tokens where `T` (`0x40`) is at count `-2` on the bytes,
held by a thread beyond the call's, the caller's, the parked ones, those
an operation in flight parks and those whose increment is pending
(`OtherStep.releaseLive`'s), reserved by no marking: two `OtherStep`s
(`otherIncShared`, `OtherStep.releaseLive`), the second ending at the
state the first started from. With `T` protected (`Q T`), protection
does not freeze its count. -/
theorem incDecLoop {Q : Nat → Prop} {hf : Nat → Nat} {s : RunState} (hd : Discipline Q hf s)
    (hl : s.Laid A hf) (ht : s.g.TokensOK) {b : ObjBody} (ho : s.g.V.heap 0x40 = some (tHdr, b))
    (ha : s.mine 0x40 + hf 0x40 + s.g.markHeld 0x40 + s.g.pendHeld 0x40 +
      s.g.L.count (.incPending 0x40) < s.g.held 0x40) (hres : ¬ s.g.Reserved 0x40)
    (hvis : 0 < s.mine 0x40 + hf 0x40) (hb : BytesAt s.g.rd 0x40 (rcBytes (-2))) :
    ∃ (c₁ p₁ c₂ p₂ : Nat → Nat) (s' : RunState), OtherStep A [] Q hf c₁ p₁ s s' ∧
      s'.g.V.heap 0x40 = some ({ tHdr with rc := -3 }, b) ∧ OtherStep A [] Q hf c₂ p₂ s' s := by
  have hinc : IncRefN 0x40 1 s.g.V s.g.rd
      (.ok ({ s.g.V with heap := s.g.V.heap.setRc 0x40 rcA }, writeBytes s.g.rd 0x40 (rcBytes rcA))) :=
    ⟨_, ho, rfl, fun x hx => writeBytes_writesOnly _ 0x40 _ x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩
  have h1 := otherIncShared (o := (tHdr, b)) hd hl ht (by simp only [GState.parkedHeld]; omega) hres ho
    (by simp [RcRange, tHdr, Layout.intMin, Layout.intMax]) (show isUnshared tHdr.rc = false by decide)
    hvis hinc
  have hdA := (h1.discipline hd).2.1
  have hlA := h1.laid hd hl
  have htA := h1.1.tokens hl ht
  have hTa : ({ s.g.V with heap := s.g.V.heap.setRc 0x40 rcA } : AllocView).heap 0x40 =
      some ({ tHdr with rc := rcA }, b) := by
    show s.g.V.heap.setRc 0x40 rcA 0x40 = _
    rw [LeanHeap.setRc_apply, iteT rfl, ho]; rfl
  have hdec : DecRefLive 0x40 { s.g.V with heap := s.g.V.heap.setRc 0x40 rcA }
      (writeBytes s.g.rd 0x40 (rcBytes rcA))
      (.ok ({ s.g.V with heap := (s.g.V.heap.setRc 0x40 rcA).setRc 0x40 (-2) },
        writeBytes (writeBytes s.g.rd 0x40 (rcBytes rcA)) 0x40 (rcBytes (-2)))) :=
    ⟨_, -2, hTa, show decRef rcA = some (-2) by decide, _, hTa, rfl,
      fun x hx => writeBytes_writesOnly _ 0x40 (rcBytes (-2)) x (by simpa [rcBytes] using hx),
      writeBytes_bytesAt _ _ _⟩
  have e0 : incSkipped tHdr.rc 1 = 0 := by decide
  have h2 := OtherStep.releaseLive (Ψ := []) (o := ({ tHdr with rc := rcA }, b)) hdA hlA htA
    (by
      show s.mine 0x40 + hf 0x40 + s.g.markHeld 0x40 + s.g.pendHeld 0x40 +
          (s.g.L ++ List.replicate (incSkipped tHdr.rc 1) (InFlight.skippedInc 0x40)).count
            (InFlight.incPending 0x40) <
        s.g.held 0x40 + (if (0x40 : Nat) = 0x40 then 1 else 0) - 0
      rw [e0]; simp only [List.replicate_zero, List.append_nil, ↓reduceIte]; omega)
    hres hTa (show rcA < 0 by decide) (show decRef rcA = some (-2) by decide) (.inl hvis) hdec
  refine ⟨_, _, _, _, _, h1, by rw [rcA_eq] at hTa; exact hTa, OtherStep.target h2 ?_⟩
  have hheap : (s.g.V.heap.setRc 0x40 rcA).setRc 0x40 (-2) = s.g.V.heap := funext fun c => by
    simp only [LeanHeap.setRc_apply]
    by_cases e : c = 0x40
    · subst e; simp [ho, tHdr]
    · simp [e]
  have hrd : writeBytes (writeBytes s.g.rd 0x40 (rcBytes rcA)) 0x40 (rcBytes (-2)) = s.g.rd :=
    funext fun x => by
      have hlen : (rcBytes rcA).length = 4 := by decide
      have hlen' : (rcBytes (-2)).length = 4 := by decide
      simp only [writeBytes, hlen, hlen']
      by_cases hx : 0x40 ≤ x ∧ x < 0x40 + 4
      · rw [iteT hx]
        have := hb (x - 0x40) (by rw [hlen']; omega)
        rw [show 0x40 + (x - 0x40) = x by omega] at this
        rw [this]; simp
      · rw [iteF hx, iteF hx]
  have hheld : (fun q => s.g.held q + (if q = 0x40 then 1 else 0) - 0 + 0 - single 0x40 q) =
      s.g.held := funext fun q => by
    by_cases e : q = 0x40
    · subst e; simp [single]
    · simp [single, e]
  have hL : s.g.L ++ List.replicate (incSkipped tHdr.rc 1) (.skippedInc 0x40) ++
      (if (rawCount rcA).isSome ∧ (-2 : Int) = rcA then [.skippedDrop 0x40] else []) = s.g.L := by
    rw [e0, iteF (show ¬ ((rawCount rcA).isSome ∧ (-2 : Int) = rcA) by decide)]; simp
  simp only [hheap, hrd, hheld, hL]

/-! ## The claim -/

def rd₁ : ByteReader := writeBytes rd 0x50 (leBytes 8 0)

theorem hw₁ : WritesOnly rd rd₁ (0x40 + 16) 8 := fun x hx =>
  writeBytes_writesOnly rd 0x50 (leBytes 8 0) x (by simpa using hx)

theorem hz₁ : WordAt rd₁ (0x40 + 16) 0 := writeBytes_bytesAt _ _ _

/-- The claimed state: `T` with both slots null, `F`'s reference the call's. -/
def σ₁ : RunState := σ.thunkClaim 0x40 tHdr 24 0x80 rd₁

theorem hQ₀ : ∀ a, (fun a => Q a ∧ a ≠ 0x40) a → Q a := fun _ h => h.1

theorem hM : ∀ a, Q a → ¬ (Q a ∧ a ≠ 0x40) → 0 < caller a := fun a hq hn => by
  have : a = 0x40 := Classical.byContradiction fun e => hn ⟨hq, e⟩
  subst this; decide

theorem claim : OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller (fun _ => 0) (argRefs [0x80]) σ σ₁ :=
  OwnStepM.thunkClaimShared (A := A) σ disc laid (by decide) rfl (by decide) (by decide) hw₁ hz₁
    (GState.callIdle_nil rfl)

theorem disc₁ : Discipline Q caller σ₁ := (claim.discipline_mut hQ₀ hM disc).2.1

theorem laid₁ : σ₁.Laid A caller := claim.laid (disc.mono hQ₀) laid

theorem toks₁ : σ₁.g.TokensOK := claim.tokens laid toks

theorem σ₁_T : σ₁.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [0, 0]) :=
  AllocView.setThunk_heap_self _ _ _ _ _ _

theorem σ₁_F : σ₁.g.V.heap 0x80 = some F := by decide

theorem σ₁_K : σ₁.g.V.heap 0x100 = some K := by decide

/-! ## The application of `F`, a shared closure -/

theorem fRefs : (ObjBody.closure 0x2000 2 [0x100]).refs = [0x100] := by decide

/-- The view after the release's increment of `F`'s capture `K`
(`lean_inc` of each fixed argument: `F` is not exclusive). -/
def VI : AllocView :=
  { σ₁.g.V with heap := fun c => (σ₁.g.V.heap c).map fun o =>
      ({ o.1 with rc := incIter o.1.rc ([0x100].count c) }, o.2) }

def rdI : ByteReader := writeBytes rd₁ 0x100 (rcBytes (-2))

theorem hincK : IncEach (ObjBody.closure 0x2000 2 [0x100]).refs σ₁.g.V rd₁ VI rdI := by
  rw [fRefs]
  refine ⟨rfl, fun x hx => ?_, fun c o hc hne => ?_⟩
  · exact writeBytes_writesOnly rd₁ 0x100 (rcBytes (-2)) x
      (by have := hx 0x100 K σ₁_K (by decide); simpa [rcBytes] using this)
  · by_cases h : c = 0x100
    · subst h
      rw [σ₁_K] at hc
      cases hc; exact writeBytes_bytesAt _ _ _
    · have h0 : [0x100].count c = 0 :=
        List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h)
      rw [h0] at hne; exact absurd rfl hne

theorem VI_F : VI.heap 0x80 = some F := by decide

/-- The view after the release's drop of `F` (`lean_dec_ref`, `-2` to
`-1`: another thread's reference remains). -/
def Vr : AllocView := { VI with heap := VI.heap.setRc 0x80 (-1) }

def rdr : ByteReader := writeBytes rdI 0x80 (rcBytes (-1))

theorem hdecF : DecRef 0x80 VI rdI (.ok (Vr, rdr)) := by
  refine ⟨_, VI_F, ?_⟩
  simp only [F, fHdr, show decRef (-2) = some (-1) by decide]
  simp only [show ¬ ((-1 : Int) = -2) by decide, ↓reduceIte]
  exact ⟨_, VI_F, rfl, fun x hx => writeBytes_writesOnly _ 0x80 (rcBytes (-1)) x
    (by simpa [rcBytes] using hx), writeBytes_bytesAt _ _ _⟩

/-- `F` released on the shared path (`ReleaseClosure`, its count not 1):
`K` incremented, then `F` dropped. -/
theorem hrel : ReleaseClosure 0x80 σ₁.g.V rd₁ Vr rdr :=
  ⟨fHdr, 0x2000, 2, [0x100], σ₁_F, by
    rw [iteF (show ¬ fHdr.rc = 1 by decide)]
    exact ⟨VI, rdI, hincK, hdecF⟩⟩

/-- After the application: `F` at `-1`, another thread's; `K` at `-2`,
`F`'s edge and the call's (the result). -/
def F₁ : Obj := (⟨-1, 0, 0, Layout.tagClosure⟩, .closure 0x2000 2 [0x100])

def K₂ : Obj := (⟨-2, 8, 0, 0⟩, .ctor [] [])

theorem Vr_F : Vr.heap 0x80 = some F₁ := by decide

theorem Vr_K : Vr.heap 0x100 = some K₂ := by decide

/-- `F`'s release from any view with `F` and `K` as at the claim leaves
`K` at `-2`: the shared path increments it and drops `F`. -/
theorem release_K {V V₁ : AllocView} {rd rd₁ : ByteReader} (hF : V.heap 0x80 = some F)
    (hK : V.heap 0x100 = some K) (h : ReleaseClosure 0x80 V rd V₁ rd₁) : V₁.heap 0x100 = some K₂ := by
  obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
  rw [hF] at ho; cases ho
  rw [iteF (show ¬ fHdr.rc = 1 by decide)] at h
  obtain ⟨V₂, rd₂, ⟨rfl, -, -⟩, o, ho, hd⟩ := h
  simp only [hF, Option.map_some, Option.some.injEq] at ho
  subst ho
  simp only [F, fHdr, fRefs, show decRef (incIter (-2) ([0x100].count 0x80)) = some (-1) by decide] at hd
  obtain ⟨o', -, rfl, -, -⟩ := hd
  simp [LeanHeap.setRc, hK, K, K₂, show incIter (-1) 1 = -2 by decide]

theorem Vr_T : Vr.heap 0x40 = some (tHdr, .sealed .thunk 24 [0, 0]) := by decide

theorem happ (E : RuntimeEnv A) : Apply1 kSpecs E 0x80 (box 0) σ₁.g.V rd₁ (.ok (0x100, Vr, rdr)) := by
  refine ⟨by simp, ?_⟩
  simp only [ApplyAux]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  refine ⟨fHdr, 0x2000, 2, [0x100], σ₁_F, ?_⟩
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  exact ⟨kSpec, rfl, Vr, rdr, hrel, trivial, ⟨[], none⟩, rfl, rfl, rfl, rfl⟩

theorem hargs (q : Nat) : argRefs ([0x100] ++ [box 0]) q = resultRefs 0x100 q := by
  unfold argRefs resultRefs
  by_cases hq : q = 0x100
  · subst hq; decide
  · by_cases hsq : IsScalar q
    · simp [hsq, hq]
    · have hb : q ≠ box 0 := fun e => hsq (e ▸ box_isScalar 0)
      simp [hsq, hq, List.count_cons]
      exact ⟨Ne.symm hb, Ne.symm hq⟩

/-- **A code returning an argument with no step meets its sequential
contract** at every entry (`CodeLiftsAt`), as in `OwnForce.lean`. -/
theorem liftsReturnSeq {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {Vc : AllocView} {rdc : ByteReader} {P : Nat → RunState → Prop}
    (x : Nat) (hx : x < addrSpace) (hxs : argRefs xs = resultRefs x)
    (hexec : ∀ obs out, spec.Exec xs Vc rdc obs out → obs = ⟨[], none⟩ ∧ out = .ok (x, Vc, rdc))
    (hbound : (⟨[], none⟩ : CallObs).demand (CallState.entry xs Vc rdc) ≤ spec.bound xs Vc.heap)
    (hP : P x κ) : CodeLiftsAt A Q Q hf E κ spec xs Vc rdc P := by
  intro hd _ _ _ hV hrd hm hmt _
  refine ⟨fun obs out h => ?_, fun obs g V₂ rd₂ h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hexec obs out h
    refine ⟨⟨⟨hx, rfl, _, .nil _, rfl, rfl, hxs, rfl, rfl⟩, trivial, fun _ h => nomatch h⟩, ?_⟩
    rw [show (⟨[], none⟩ : ICallObs) = (⟨[], none⟩ : CallObs).toI from rfl, CallObs.toI_demand]
    exact hbound
  · obtain ⟨rfl, he⟩ := hexec obs _ h
    cases he
    refine ⟨⟨[], none⟩, rfl, fun h => absurd rfl h, fun K hK => ?_⟩
    cases hK
    have e : (⟨Vc, rdc, resultRefs x, [], []⟩ : CallState) = CallState.entry xs κ.g.V κ.g.rd := by
      rw [hV, hrd, CallState.entry, hxs]
    rw [e, RunState.lift_entry hm (fun q => by have := hd.held_ge q; omega) hmt]; exact hP

/-- `liftsReturnSeq` as the contract among other threads, for a code no
other thread interferes with. -/
theorem liftsReturn {Ψ : RetPolicy} {Q : Nat → Prop} {hf : Nat → Nat} {E : RuntimeEnv A} {κ : RunState}
    {spec : CodeSpec} {xs : List Nat} {Vc : AllocView} {rdc : ByteReader} {P : Nat → RunState → Prop}
    (x : Nat) (hx : x < addrSpace) (hxs : argRefs xs = resultRefs x)
    (hexec : ∀ obs out, spec.Exec xs Vc rdc obs out → obs = ⟨[], none⟩ ∧ out = .ok (x, Vc, rdc))
    (hbound : (⟨[], none⟩ : CallObs).demand (CallState.entry xs Vc rdc) ≤ spec.bound xs Vc.heap)
    (hP : P x κ) (hS : spec.SeqI := by exact fun _ _ _ _ _ => Iff.rfl) :
    ILiftsAt A Ψ Q Q hf E κ spec xs Vc rdc P :=
  (liftsReturnSeq x hx hxs hexec hbound hP).iLiftsAt hS fun _ h => h


/-- A drop of a count it does not exhaust exhausts nothing. -/
theorem no_exhaust {H : LeanHeap} {a : Nat} {o : Obj} (ho : H a = some o)
    (hn : (rcKind o.1.rc).logical ≠ some 1) (c : Nat) : ¬ DropExhausts H a c := fun hc => by
  obtain ⟨o', ho', h1⟩ := hc.root
  rw [ho] at ho'; cases ho'; exact hn h1

/-- The application's domain at the claimed state: the shared release's
(`F` at `-2`: its capture `K` and itself unprotected, its drop
exhausting nothing), the code's run the empty one, the capture's
reference, the callee's after the release's increment, its result's. -/
theorem hdom (E : RuntimeEnv A) {P : Nat → RunState → Prop}
    (hP : ∀ u : RunState, u.g.V.heap 0x100 = some K₂ → P 0x100 u) :
    ApplyDom A [] Q Q caller kSpecs E P 2 σ₁ 0x80 [box 0] := by
  simp only [ApplyDom, ApplyDomP]
  rw [iteF (show ¬ IsScalar 0x80 by decide)]
  intro hdr fn ar fixed ho
  rw [σ₁_F] at ho
  cases ho
  simp only [show applyCase ([0x100] : List Nat).length 2 [box 0].length = .exact by decide]
  refine ⟨⟨fun h => absurd h (by decide), fun _ => ⟨fun w hw hq => ?_, fun _ => by decide,
      fun h => absurd h (no_exhaust (o := F) (by decide) (by decide) _)⟩⟩,
    fun spec hS Vc rdc' hrel s₁ hRE => ?_⟩
  · rw [fRefs, List.mem_singleton] at hw; subst hw
    rcases hq with h | h
    · exact h.elim
    · exact absurd h (by decide)
  simp only [kSpecs, ↓reduceIte, Option.some.injEq] at hS
  subst hS
  refine liftsReturn 0x100 (by decide) (funext hargs) (fun obs out h => ?_) (Nat.le_refl 0)
    (hP _ (by obtain ⟨-, -, -, -, rfl⟩ := hRE; exact release_K σ₁_F σ₁_K hrel))
  match out, h with
  | .ok (r, W, rdw), ⟨h0, hg, h1, h2⟩ =>
    have hg' : [0x100] ++ [box 0] = [r, box 0] := hg
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hg'
    subst h0 hg' h1 h2; exact ⟨rfl, rfl⟩

/-! ## The winner's run -/

theorem argRefs_F (q : Nat) : argRefs (0x80 :: [box 0]) q = argRefs [0x80] q := by
  rw [show (0x80 : Nat) :: [box 0] = [0x80] ++ [box 0] from rfl, argRefs_append,
    LeanObjectModel.argRefs_singleton (box 0)]
  simp [resultRefs, box_isScalar]

/-- What a published object with no reference reaches by owning edges
is itself alone. -/
theorem leaf_only {H : LeanHeap} {L : List InFlight} {a : Nat} {o : Obj} (hK : H a = some o)
    (hr : o.2.refs = []) {x : Nat} (h : OwnedReach H L (fun _ => True) (· = a) x) : x = a := by
  induction h with
  | root h => exact h
  | edge _ ho hlt _ ih =>
    subst ih
    rw [hK] at ho; cases ho
    rw [hr] at hlt; simp at hlt

def rd' : ByteReader := writeBytes rdr 0x48 (leBytes 8 0x100)

/-- **The winner's forcing of the shared `T`, with another thread's
increment and drop of `T` inside it** (`ThunkForceShared.winnerRun`):
the claim, the other thread's `lean_inc_ref` (`-2` to `-3`) and
`lean_dec_ref` (`-3` to `-2`) of the protected `T` (`incDecLoop`), the
application of `F` (`ApplyAux.nestRun`, the shared release: `K`
incremented to `-2`, `F` dropped to `-1`, `K` returned), the
publication of `K`, multi-threaded (`hpub`). `T` ends forced to `K` at
count `-2`, `F` live at `-1` (another thread's), `K` at `-2` (`F`'s
edge, `T`'s value), the call holding what it held, in a laid-out state
of the discipline. -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ u.g.V.heap 0x40 = some (tHdr, .sealed .thunk 24 [0x100, 0]) ∧
      u.g.V.heap 0x80 = some F₁ ∧ u.g.V.heap 0x100 = some K₂ ∧
      Discipline Q caller u ∧ u.Laid A caller := by
  obtain ⟨_, _, _, _, σa, hinc, hTa, hdec⟩ := incDecLoop disc₁ laid₁ toks₁ σ₁_T (by decide)
    (GState.not_reserved_nil rfl _) (by decide) (by decide)
  obtain ⟨c₂, p₂, u, hrun, huV, hurd, hum, -, hui, -⟩ :=
    ApplyAux.nestRun (A := A) (fun _ h => h) (fun _ h h' => absurd h h') 2
      σ₁ (happ E).2 (hdom E (P := fun _ _ => True) fun _ _ => trivial) disc₁ laid₁ toks₁
      (GState.callIdle_nil rfl)
      (fun q => by
        rw [argRefs_F]
        show argRefs [0x80] q ≤ 0 + argRefs [0x80] q
        omega)
  have hmid : GRun (OwnStep A [] Q caller) (OtherStep A [] Q caller) _ _ σ₁ u :=
    .env hinc (.env hdec hrun.of_above)
  have hmu : ∀ q, u.mine q = σ.mine q + resultRefs 0x100 q := fun q => by
    have := hum q
    rw [argRefs_F] at this
    show u.mine q = 0 + resultRefs 0x100 q
    change u.mine q + argRefs [0x80] q = (0 + argRefs [0x80] q) + resultRefs 0x100 q at this
    omega
  have huK : u.g.V.heap 0x100 = some K₂ := by rw [huV]; exact Vr_K
  obtain ⟨c, p, hdr₂, ht2, -, hgrun, hmine, hT, hdu, hlu, -, -⟩ :=
    ThunkForceShared.winnerRun (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ hmid hmu hui (fun h => absurd h (by decide))
      (fun _ x hx => by
        obtain rfl := leaf_only huK rfl hx
        exact ⟨K₂, huK, by decide⟩)
      (rd' := rd') (by rw [hurd]; exact fun x hx => writeBytes_writesOnly rdr 0x48 _ x (by simpa using hx))
      (writeBytes_bytesAt _ _ _)
  have e : hdr₂ = tHdr := by
    rw [huV, Vr_T] at ht2
    cases ht2; rfl
  subst e
  refine ⟨c, p, _, hgrun, hmine, hT, ?_, ?_, hdu, hlu⟩
  · show (u.g.V.setThunk 0x40 tHdr 24 0x100 0).heap 0x80 = some F₁
    rw [huV]; decide
  · show (u.g.V.setThunk 0x40 tHdr 24 0x100 0).heap 0x100 = some K₂
    rw [huV]; decide

/-- **The same forcing from the closure's contract, its outcome**
(`ThunkForceShared.ownRun`): `F`'s application (`happ`, the shared
release, in its domain `hdom`), then no marking (`K` already
multi-threaded at the application's end: `MarkPhase`'s other-threads-only
alternative, the empty run), then the store. The outcome comes from
`ownRun`, its phases one run from `σ` (`Outcome.run`); the run here is
`ownRun`'s extended in front by the other thread's increment and drop
of the protected `T` (`incDecLoop`: before the claim, `T` at `-2` to `-3`
and back to `σ`), another run to the same end. (`ownRun`'s marking phase cannot host them: `hmark` is given
for every state of the discipline at the application's view, whose
ledger and holdings it does not fix; one with a `decPending` of `T`, a
release of the other thread's reference not yet committed, has no
other thread holding `T`.) -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x100, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧
      ThunkForceShared.Outcome A [] Q caller kSpecs E 0x40 0x100 σ u := by
  obtain ⟨c, p, u, hR, hm, hT, hd, hl, -, -, hr0, hm', hT', hO⟩ :=
    ThunkForceShared.ownRun (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ (happ E) (hdom E fun _ _ => trivial)
      (fun h => absurd h (by decide))
      (fun u₀ _ _ _ _ huV _ _ => by
        have huK : u₀.g.V.heap 0x100 = some K₂ := by rw [huV]; exact Vr_K
        exact ⟨u₀, .inl ⟨⟨_, _, .done _⟩, .inr ⟨K₂, huK, by decide⟩⟩, rfl, fun _ x hx => by
          obtain rfl := leaf_only huK rfl hx
          exact ⟨K₂, huK, by decide⟩⟩)
  obtain ⟨_, _, _, _, σa, hinc, hTa, hdec⟩ := incDecLoop disc laid toks rfl (by decide)
    (GState.not_reserved_nil rfl _) (by decide) (by decide)
  have hR' : GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) _ _ σ u :=
    .env hinc (.env hdec hR)
  exact ⟨_, _, u, hR', hm, hT, hd, hl, hr0, hm', hT', hO⟩

/-- **The same forcing, the marking derived**
(`ThunkForceShared.ownRunPrivate`): no marking premise; the
application's continuation (`hdom`'s `P`) is `K`'s privacy at the
selected outcome, `K` multi-threaded at the release's view
(`release_K`, `ResultPrivate`'s second case), and the marking phase,
none, derived at the application's end
(`ThunkForceShared.MarkPhase.of_result`: `K`'s graph shared by
`Discipline.reach_shared`). -/
example (E : RuntimeEnv A) : ∃ (c p : Nat → Nat) (u : RunState),
    GRun (OwnStepM A [] (fun a => Q a ∧ a ≠ 0x40) Q caller) (OtherStep A [] Q caller) c p σ u ∧
      u.mine = σ.mine ∧ (∃ hdr₂, u.g.V.heap 0x40 = some (hdr₂, .sealed .thunk 24 [0x100, 0])) ∧
      Discipline Q caller u ∧ u.Laid A caller ∧
      ThunkForceShared.Outcome A [] Q caller kSpecs E 0x40 0x100 σ u := by
  obtain ⟨c, p, u, hR, hm, hT, hd, hl, -, -, hO⟩ :=
    ThunkForceShared.ownRunPrivate (A := A) σ disc laid toks (GState.callIdle_nil rfl) (.inr rfl)
      (by decide) rfl (by decide) (by decide) hw₁ hz₁ (happ E)
      (hdom E fun _ hu _ _ _ => .inr (.inl ⟨K₂, hu, by decide⟩))
      (fun h => absurd h (by decide))
  exact ⟨c, p, u, hR, hm, hT, hd, hl, hO⟩

/-! ## The publication's guards -/

/-- **A scalar result publishes nothing**: `winnerRun`'s `hpub` asks
only of a heap result (`0 < argRefs [r] r`), which `lean_box(0)` is not,
so for it the premise holds whatever the heap. -/
example : ¬ 0 < argRefs [box 0] (box 0) := by decide

/-- A claimed shared thunk the caller's frame holds, an unshared
constructor `U` (`0x100`, count 1) and a multi-threaded constructor `P`
(`0x200`, count `-1`) whose field is `U`. -/
def uT : Obj := (tHdr, .sealed .thunk 24 [0, 0])

def U : Obj := (⟨1, 8, 0, 0⟩, .ctor [] [])

def P : Obj := (⟨-1, 16, 1, 0⟩, .ctor [0x100] [])

def ul : List (Nat × Obj) := [(0x40, uT), (0x100, U), (0x200, P)]

def us : RunState :=
  ⟨⟨⟨.ofList ul, [], [(0x40, 24), (0x100, 8), (0x200, 16)]⟩, readerOf ul,
    heldOf [(0x40, 2), (0x200, 1)], [], [], [], [], [], [], []⟩, single 0x200, fun _ => False,
    fun _ => False, none⟩

/-- **Publishing an unshared object into a shared thunk is rejected**:
`OwnStepM.thunk`'s publication premise (`publish`), for a store of `U`
into `T` (consuming `argRefs [0x100]`), fails at `U` itself, reached
from the stored reference and unshared (`lean_thunk_get_core` marks the
result first). -/
example : ¬ ∀ z x, 0 < argRefs [0x100] z → OwnedReach us.g.V.heap us.g.L (fun _ => True) (· = z) x →
      ∃ ox, us.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false ∧ ¬ us.g.Marked x := fun h => by
  obtain ⟨ox, hx, hsh, -⟩ := h 0x100 0x100 (by decide) (.root rfl)
  rw [show us.g.V.heap 0x100 = some U from rfl] at hx
  cases hx; exact absurd hsh (by decide)

/-- **Publishing a shared object reaching an unshared one is rejected**:
the publication premise asks of the result's whole owned graph, not of
its root alone. For the call's store of the multi-threaded `P`, whose
field is the unshared `U`, `OwnStepM.thunkValueShared`'s `hpub` (and so
`winnerRun`'s, `ownRun`'s marking phase's) fails at `U`, reached
through `P`'s field (`lean_mark_mt` would have marked it: a
multi-threaded object's children are multi-threaded). -/
example : ¬ (0 < argRefs [0x200] 0x200 → ∀ x, OwnedReach us.g.V.heap us.g.L (fun _ => True) (· = 0x200) x →
      ∃ ox, us.g.V.heap x = some ox ∧ isUnshared ox.1.rc = false) := fun h => by
  have hr : OwnedReach us.g.V.heap us.g.L (fun _ => True) (· = 0x200) 0x100 :=
    .edge (.root rfl) (rfl : us.g.V.heap 0x200 = some P) (by decide) trivial
  obtain ⟨ox, hx, hsh⟩ := h (by decide) 0x100 hr
  rw [show us.g.V.heap 0x100 = some U from rfl] at hx
  cases hx; exact absurd hsh (by decide)

/-- `P` itself passes the root check: the rejection is the graph's. -/
example : ∃ ox, us.g.V.heap 0x200 = some ox ∧ isUnshared ox.1.rc = false := ⟨P, rfl, by decide⟩

end LeanObjectModelTests.OwnForceSharedWinner
