/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.RefSTApply

/-!
# A code exchanging a ref it allocated (`FreshSwap`)

A one-entry table whose code, called on `lean_box(0)`, allocates a
single-threaded ref holding `lean_box(0)` (word 1; `lean_alloc_object`, the
bytes written into its block, its publication at a fresh `p`; the
states of `RefSTApply.lean`'s `CutFrom.allocRefObs`), then exchanges
it for `lean_box(1)` (word 3) (`lean_st_ref_swap` on the single-threaded
path), and returns `p`. Every ref its executions exchange is absent at
its entry, so the table meets the frame devices through their
sufficient conditions (`CodeSpecs.swapsUnprotectedLaid_of_absent`,
`CodeSpecs.swapsUnprotected_of_absent`), and each device applies at an
admissible entry, over a nonempty ledger, to the code's actual exchange
(`laid_at_entry`, `seq_at_entry`). Its execution is a run of the contract with
exchanges from the entry (`post`), so the table's `Exec` is not vacuous
and its exchange is a real one; as in `CutFrom`, the block's freshness
in the environment (`AllocView.FreshBlock`) is a hypothesis on `E`.

The pieces are stated over any entry view and bytes, for reuse by
REFST-APPLY-2b's tests. `ExecI` is a hand-written transcript.
-/

namespace LeanObjectModelTests.FreshSwap

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.RefSTApply.CutFrom (Va gS3 gS_extent gS_refs refs3 argRefs_box)
open LeanObjectModelTests.MarkEvent.SwapLiftST (gS)

private abbrev A : AddrProfile := .aarch64_va48

abbrev G₀ : Nat → Prop := fun _ => False

/-- After the allocation of the block at `p`. -/
def a₁ (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨Va V p, rd, argRefs [box 0], [(p, 16)], []⟩

/-- After the write of the ref's bytes. -/
def a₂ (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨Va V p, writeBytes rd p gS.encode, argRefs [box 0], [(p, 16)], []⟩

/-- After the publication: the call holds the ref. -/
def a₃ (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨(Va V p).publish p gS, writeBytes rd p gS.encode,
    fun q => argRefs [box 0] q - gS.2.refs.count q + if q = p then 1 else 0,
    [(p, 16)].erase (p, gS.extent), []⟩

/-- After the exchange of `lean_box(0)` for `lean_box(1)` in the ref. -/
def swapEnd (V : AllocView) (rd : ByteReader) (p : Nat) : CallState :=
  ⟨{ (a₃ V rd p).view with heap := (a₃ V rd p).view.heap.set p gS3 },
    writeBytes (writeBytes rd p gS.encode) p gS3.encode,
    fun q => (a₃ V rd p).held q + gS.2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    (a₃ V rd p).raw, (a₃ V rd p).resv⟩

def events (V : AllocView) (rd : ByteReader) (p : Nat) : List CallEvent :=
  [.own (a₁ V rd p), .own (a₂ V rd p), .own (a₃ V rd p), .refSwap .swap p (swapEnd V rd p)]

def obs (V : AllocView) (rd : ByteReader) (p : Nat) : ICallObs := ⟨events V rd p, none⟩

/-- **Allocate a ref, then exchange its word**: from any entry on
`lean_box(0)` with `p` absent, the execution `obs`, returning `p`. -/
def spec : CodeSpec where
  Pre _ _ _ := True
  Exec xs V rd io out := ∃ p, xs = [box 0] ∧ V.heap p = none ∧ io = obs V rd p ∧
    out = .ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)

/-- The table: the code at `0x7000`. -/
def specs : CodeSpecs := fun fn => if fn = 0x7000 then some spec else none

theorem refs_events (V : AllocView) (rd : ByteReader) (p : Nat) :
    CallEvent.refs (events V rd p) = [p] := rfl

/-- **Every ref the table's executions exchange is absent at the
entry**: the hypothesis of the frame devices' sufficient conditions. -/
theorem absent : ∀ fn sp, specs fn = some sp → ∀ args V rd io out, sp.Exec args V rd io out →
    ∀ x ∈ CallEvent.refs io.events, V.heap x = none := by
  intro fn sp h args V rd io out hx x hm
  simp only [specs] at h
  split at h
  · cases h
    obtain ⟨p, -, hn, rfl, -⟩ := hx
    rw [show (obs V rd p).events = events V rd p from rfl, refs_events] at hm
    rw [List.mem_singleton.mp hm]; exact hn
  · cases h

theorem not_scalar {p : Nat} (hok : ObjAddrOK A p 16) : ¬ IsScalar p := fun h => by
  simp only [IsScalar] at h; have := hok.2.1; omega

/-- `lean_st_ref_swap(p, 3)` on the single-threaded path, from the
publication. -/
theorem effect {V : AllocView} {rd : ByteReader} {p : Nat} (hok : ObjAddrOK A p 16) :
    RefSwapEffect A G₀ .swap (a₃ V rd p) p (swapEnd V rd p) :=
  ⟨gS, 16, 1, 3, writeBytes (writeBytes rd p gS.encode) p gS3.encode,
    .root (.inl (by simp [a₃, argRefs_box, gS_refs])), by simp [a₃, AllocView.publish], rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs3]; exact Nat.zero_le _,
    by have := writeBytes_writesOnly (writeBytes rd p gS.encode) p gS3.encode
       rwa [show gS3.encode.length = gS.extent by decide] at this,
    ObjAt.of_encode (o := gS3) (by rw [show gS3.extent = 16 by decide]; exact hok) (by decide)
      (by decide) (writeBytes_bytesAt _ _ _),
    rfl⟩

/-- **The execution is a run of the contract from the entry**: the
allocation, the write, the publication, the exchange. -/
theorem run (E : RuntimeEnv A) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hfresh : V.FreshBlock E 16 p) (hpk : Packable p) (hu : p + 16 ≤ A.top) :
    IRun E G₀ (CallState.entry [box 0] V rd) (events V rd p) (swapEnd V rd p) := by
  obtain ⟨hn, hE, hok, hap⟩ := hfresh
  exact .own (.alloc hpk hu (by decide) ⟨hn, hE, hok, hap, rfl, fun _ _ => rfl⟩) <|
    .own (.init (p := p) (n := 16) (q := p) (m := gS.encode.length) List.mem_cons_self
      (Nat.le_refl _) (by rw [show gS.encode.length = 16 by decide]; exact Nat.le_refl _)
      (writeBytes_writesOnly rd p _)) <|
    .own (.publish (p := p) (o := gS) (by rw [gS_extent]; exact List.mem_cons_self)
      (ObjAt.of_encode (by rw [gS_extent]; exact hok) (by decide) (by decide)
        (writeBytes_bytesAt _ _ _)) rfl ⟨rfl, rfl, by decide⟩ (fun _ _ h => by cases h)
        (by simp [gS]) (by rw [gS_refs]; simp)) <|
    .refSwap (effect hok) (.nil _)

/-- **The execution meets the contract** (`ICallPost`), returning `p`
with the call's reference to it, and is the code's (`spec.Exec`): the
table's `Exec` admits a real exchange of a ref absent at the entry. -/
theorem post (E : RuntimeEnv A) (P : CallPolicy) {V : AllocView} {rd : ByteReader} {p : Nat}
    (hfresh : V.FreshBlock E 16 p) (hn : V.heap p = none) (hpk : Packable p)
    (hu : p + 16 ≤ A.top) :
    spec.Exec [box 0] V rd (obs V rd p) (.ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)) ∧
      ICallPost E G₀ P [box 0] V rd (obs V rd p)
        (.ok (p, (swapEnd V rd p).view, (swapEnd V rd p).bytes)) ∧
      CallEvent.refs (obs V rd p).events = [p] := by
  have hpns := not_scalar hfresh.2.2.1
  refine ⟨⟨p, rfl, hn, rfl, rfl⟩,
    ⟨by unfold Packable at hpk; unfold addrSpace; omega, rfl, swapEnd V rd p, run E hfresh hpk hu,
      rfl, rfl, ?_, ?_, rfl⟩, rfl⟩
  · funext q
    show argRefs [box 0] q - gS.2.refs.count q + (if q = p then 1 else 0) + gS.2.refs.count q -
      (ObjBody.sealed .ref 16 [3]).refs.count q = resultRefs p q
    simp only [argRefs_box, gS_refs, refs3, List.count_nil, Nat.sub_zero, Nat.zero_add,
      Nat.add_zero, resultRefs]
    by_cases hq : q = p
    · subst hq; simp [hpns]
    · simp [hq]
  · show [(p, 16)].erase (p, gS.extent) = []
    simp [gS_extent]

/-! ## The devices at an admissible entry

`CutFrom`'s entry view `V₀` (the box `c` at `0x40`, at `-2`), the code
called on `lean_box(0)` over the nonempty ledger `LE` (another thread's
pending drop of `c`, a funded root), `c`'s other reference outside: the
context of both frame devices holds there, and each applies to the
code's actual execution from a fresh block, its exchanged ref `p` not
one the references outside keep. -/

section AtEntry

open LeanObjectModelTests.RefSTApply.CutFrom (V₀ rd₀ l₀ V₀_heap wf₀)

/-- Another thread's pending drop of `c`. -/
def LE : List InFlight := [.decPending 0x40]

/-- The references outside: the other thread's to `c`. -/
def extE : Nat → Nat := heldOf [(0x40, 1)]

/-- `c` is a funded root on `LE`, on any heap. -/
theorem keptE (H : LeanHeap) : Kept (fun _ => 0) LE [] H 0x40 :=
  .root List.not_mem_nil (by decide)

theorem readsE {G : Nat → Prop} (s : CallState) : CallReads G (fun _ => 0) LE [] s where
  cleanSource e he _ _ := by
    simp only [LE, List.mem_singleton] at he; subst he
    exact ⟨by simp [InFlight.src], fun _ h => by cases h⟩
  edgeBacked _ _ h := by simp [LE] at h
  target e he c _ hc _ _ _ := by
    simp only [LE, List.mem_singleton] at he; subst he
    simp only [InFlight.target] at hc; subst hc
    exact .inr (keptE _)

/-- **The code's entry over the global invariant**: `c`'s count `2` is
its reference outside and the pending drop. -/
theorem callGlobalE : CallGlobal extE (LE ++ []) [] (CallState.entry [box 0] V₀ rd₀) [] where
  inv := by
    have hh : (fun q => extE q + (CallState.entry [box 0] V₀ rd₀).held q) = heldOf [(0x40, 1)] :=
      funext fun q => by
        show extE q + argRefs [box 0] q = _
        rw [argRefs_box]; rfl
    rw [hh]
    exact ⟨globalCount_of_check (l := l₀) (by decide), fun _ h => nomatch h⟩
  skips := UntrackedSkips.nil _
  objs c o ho := by
    obtain ⟨rfl, rfl⟩ := V₀_heap ho
    exact ⟨by unfold RcRange; decide, by decide⟩
  raw_pending _ h := nomatch h
  raw_pos _ h := nomatch h
  raw_free _ h := nomatch h
  raw_nodup := List.nodup_nil
  resv_pending _ h := nomatch h
  resv_nodup := List.nodup_nil
  resv_raw _ h := nomatch h

theorem storageE : DropStorage V₀ (fun q => 0 < argRefs [box 0] q ∨ G₀ q) := fun c _ o ho _ => by
  obtain ⟨rfl, rfl⟩ := V₀_heap ho
  exact ⟨⟨16, by simp [V₀]⟩, by unfold Packable; decide⟩

theorem readsLaidE : (CallState.entry [box 0] V₀ rd₀).ReadsLaid A G₀ [] :=
  CallState.ReadsLaid.of_laid wf₀.laid storageE (fun _ h => nomatch h) (fun _ h => nomatch h)

/-- The sequential frame: `c`'s two references outside. -/
def FE : CallFrame := ⟨heldOf [(0x40, 2)], []⟩

theorem entryE : EntryOK A FE G₀ [box 0] V₀ rd₀ :=
  entryOK_of wf₀
    (RCChecks.rcSoundMT_of_B (RCChecks.support_ofList (l := l₀) (by decide)) (by decide))
    (fun a ha hns => by
      simp only [List.mem_singleton] at ha; subst ha; exact absurd (box_isScalar 0) hns)
    (fun q hq => by
      by_cases h : q = 0x40
      · subst h; rfl
      · simp [FE, heldOf, List.lookup, beq_false_of_ne h] at hq)
    (fun _ h => h.elim) (fun _ h => nomatch h) storageE

/-- A fresh block's address holds no object of `V₀`. -/
theorem absent_of_apart {p : Nat} (hap : V₀.Apart p 16) : V₀.heap p = none := by
  cases h : V₀.heap p with
  | none => rfl
  | some o =>
    obtain ⟨rfl, rfl⟩ := V₀_heap h
    have := hap.1 0x40 _ h
    revert this; decide

theorem exec_at {E : RuntimeEnv A} {p : Nat} (hfresh : V₀.FreshBlock E 16 p) :
    spec.Exec [box 0] V₀ rd₀ (obs V₀ rd₀ p)
      (.ok (p, (swapEnd V₀ rd₀ p).view, (swapEnd V₀ rd₀ p).bytes)) :=
  ⟨p, rfl, absent_of_apart hfresh.2.2.2, rfl, rfl⟩

theorem mem_refs (V : AllocView) (rd : ByteReader) (p : Nat) :
    p ∈ CallEvent.refs (obs V rd p).events := by
  rw [show (obs V rd p).events = events V rd p from rfl, refs_events]
  exact List.mem_singleton_self _

/-- **The frame device at an admissible entry, on a real exchange**:
the context of `CodeSpec.SwapsUnprotectedLaidOn` holds at the code's
entry on `V₀` over the nonempty ledger `LE`, and the device
(`CodeSpecs.swapsUnprotectedLaid_of_absent`) applied to the code's
execution from a fresh block says its exchanged `p` is not one the
references outside keep. -/
theorem laid_at_entry {E : RuntimeEnv A} {p : Nat} (hfresh : V₀.FreshBlock E 16 p) :
    spec.Exec [box 0] V₀ rd₀ (obs V₀ rd₀ p)
        (.ok (p, (swapEnd V₀ rd₀ p).view, (swapEnd V₀ rd₀ p).bytes)) ∧
      p ∈ CallEvent.refs (obs V₀ rd₀ p).events ∧ ¬ GlobalProtected extE LE V₀.heap p :=
  ⟨exec_at hfresh, mem_refs _ _ _,
    CodeSpecs.swapsUnprotectedLaid_of_absent (A := A) (B := fun _ => 0) (L := LE) (D := []) absent
      0x7000 spec rfl [box 0] V₀ rd₀ _ G₀ extE [] [] [] (by decide) (fun _ h => h.elim)
      (fun _ => Nat.zero_le _) callGlobalE (UntrackedResets.nil _) (readsE _) (fun _ h => h)
      readsLaidE trivial _ (exec_at hfresh) p (mem_refs _ _ _)⟩

/-- **The sequential frame device at an admissible entry, on a real
exchange** (`CodeSpecs.swapsUnprotected_of_absent`, at `EntryOK`). -/
theorem seq_at_entry {E : RuntimeEnv A} {p : Nat} (hfresh : V₀.FreshBlock E 16 p) :
    p ∈ CallEvent.refs (obs V₀ rd₀ p).events ∧ ¬ Protected FE V₀.heap p :=
  ⟨mem_refs _ _ _,
    CodeSpecs.swapsUnprotected_of_absent (A := A) absent 0x7000 spec rfl FE [box 0] V₀ rd₀
      (by decide) entryE trivial _ _ (exec_at hfresh) p (mem_refs _ _ _)⟩

end AtEntry

end LeanObjectModelTests.FreshSwap
