/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ClosureGlobal
public import LeanObjectModel.BigNumMore

/-!
# The big-number operations as global steps (milestone 5)

The big-number contracts of `BigNum.lean`, `BigNumOps.lean` and
`BigNumMore.lean`, each as one step over the global invariant
(`GlobalInv`), with the ledger it leaves exact, as `ClosureGlobal.lean`
states the closure contracts.

- **The results.** `BigResult.globalInv`: a small result is the word the
  contract names (for `NatResultFrom` and `IntResultFrom` a box, a tagged
  scalar) and changes no object, count or entry (only scratch bytes); a fresh big number at `r` is an allocation
  (`GlobalCount.alloc`), with no entry added; a result shared with an
  argument is that argument's `lean_inc` (`GlobalInv.incEach_skips`, the
  skips of `IncEachSkips` on `[r]`). In every case the thread holds the
  result's reference when it is not a tagged scalar, and the entries
  added are `IncEachSkips`'s for `[r]` (none for a fresh `r`, which has no
  object before) or none (for a result not among the arguments that may
  be shared). `NatResultFrom.globalInv`, `IntResultFrom.globalInv`,
  `NatResult.globalInv` and `IntResult.globalInv` state it for the
  `Nat` and `Int` results, by whether the result word is a tagged scalar.
  `NewObj.globalInv` is a fresh object whose references the thread moves
  into it (`GlobalCount.fillFresh`), `StringResult.globalInv` a fresh
  string.
- **The operations.** Every operation with a number result, through the
  `_result` lemmas that reduce it to its result's contract: the thread
  holds the result's reference, and an operation that may return an
  argument (`NatBigOp` and `IntBigOp` with `mayShare`, `NatBigMod`,
  `NatGcd`) adds the skips of that argument's `lean_inc`; the others add
  none. The comparisons and the reads (`NatBigCmp`, `NatDecEq`,
  `IntBigCmp`, `NatLog2`, `NatHash`, ...) change nothing. The conversions
  that consume an owned argument: `NatToInt` (the argument returned, or
  a fresh `Int` for a large tagged scalar), `BigIntToNat` and `IntToNat`
  (the argument returned, or dropped for a small result: `DropSkips`),
  and `DecodeDecimalLit` (`lean_decode_decimal_lit`: the string dropped,
  `DropSkips`, then a fresh `Nat` moved into a fresh `Option`
  constructor).

The domains: every object is at least a header long (so a fresh block
has no object, `AllocView.FreshBlock.heap_none`), and an argument a
result shares (the one returned, as a big number) is not being deleted,
at a count in `m_rc`'s range; the consuming conversions' argument is
among the references the threads hold (`held`, which counts them all
together: that it is the caller's own is the interference rules'
business), and a drop has `DropPreGlobal`'s ledger condition
(`DropLedgerOK`), asked only on the path that drops.

The ledger is at the call's granularity (`BigTemp.lean`): the
temporary references the runtime's code takes and drops on an argument
(`TempSafe`, `tempRun_balanced` in `BigNum.lean`), which at a frozen
tracked count record a `skippedInc` and a `skippedDrop` each
(`tempSkips`), are erased at the call's boundary, each open one with its
private reference and each completed pair together; a shared result's
`lean_inc` and its skips (`IncEachSkips`) stay. The erasure is sound at
every state of the call's window under the interference assumption for
big-number calls (`BigTempQuiet.project`). At a live shared count a pair
whose drop skips after its increment wrote does not cancel, and its
`skippedDrop` stays as the leaked increment's account (`BigTempLive.lean`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

section Results

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {E : RuntimeEnv A} {r : Nat}

/-- The increments of an address with no object skip nothing. -/
theorem IncEachSkips.of_none {H : LeanHeap} {r : Nat} {L₂ : List InFlight} (hr : H r = none)
    (h : IncEachSkips H [r] L₂) : L₂ = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨c, rfl⟩ := h.1 x hx
  have hc := h.2 c
  have hpos := List.count_pos_iff.mpr hx
  by_cases hcr : c = r
  · subst hcr; rw [hr] at hc; simp at hc; omega
  · have h0 : [r].count c = 0 :=
      List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact hcr)
    rw [h0] at hc
    cases hH : H c with
    | none => rw [hH] at hc; simp at hc; omega
    | some o => rw [hH] at hc; simp [incEachSkipped] at hc; omega

theorem count_singleton_single (r c : Nat) : [r].count c = single r c := by
  by_cases h : c = r
  · subst h; simp
  · rw [List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact h), single_ne h]

/-- The empty list of increments skips nothing. -/
theorem IncEachSkips.nil (H : LeanHeap) : IncEachSkips H [] [] :=
  ⟨by simp, fun c => by cases H c <;> rfl⟩

/-- **A number result as one step over the global invariant.** Small:
the word `w`, nothing changed. Otherwise a fresh big number (an
allocation, no entry added: `IncEachSkips` on `[r]` admits none, the
address having no object before) or one of `share` with one `lean_inc`
(its skips). The thread then holds the result's reference when it is not
small; the result is not a tagged scalar then; and a result outside
`share` adds no entry. -/
theorem BigResult.globalInv {small : Prop} [Decidable small] {w : Nat} {bytes : List UInt8}
    {share : List Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hsh : ¬ IsScalar r → r ∈ share → r ∉ D ∧ ∀ o, V.heap r = some o → RcRange o.1.rc)
    (hr : BigResult E small w bytes share V rd (.ok (r, V', rd'))) :
    (small → r = w) ∧ (¬ small → ¬ IsScalar r) ∧
      ∃ L₂, IncEachSkips V.heap (if small then [] else [r]) L₂ ∧ (r ∉ share → L₂ = []) ∧
        GlobalInv V' (fun c => held c + if small then 0 else single r c) (L ++ L₂) D := by
  simp only [BigResult] at hr
  split at hr
  · next hs =>
    obtain ⟨rfl, rfl, -⟩ := hr
    exact ⟨fun _ => rfl, fun h' => absurd hs h', [], by simpa [hs] using IncEachSkips.nil _,
      fun _ => rfl, by simpa [hs] using h⟩
  · next hs =>
    rcases hr with hn | hb
    · obtain ⟨-, other, cap, -, hf, rd₁, -, -, -, rfl⟩ := hn
      have hrn : V.heap r = none := hf.heap_none hext
      have hsc : ¬ IsScalar r := by
        have := hf.2.2.1.2.1; unfold IsScalar; omega
      have hG := h.1.alloc hrn (bigObj other cap bytes) (by simp [bigObj, ObjBody.refs, ObjBody.fields])
        (by simp [bigObj, bigHdr]; decide)
      refine ⟨fun h' => absurd h' hs, fun _ => hsc, [], ?_, fun _ => rfl, ?_⟩
      · simp only [hs, ite_false]
        exact ⟨by simp, fun c => by
          by_cases hcr : c = r
          · subst hcr; simp [hrn]
          · have h0 : [r].count c = 0 :=
              List.count_eq_zero_of_not_mem (by rw [List.mem_singleton]; exact hcr)
            rw [h0]
            cases V.heap c <;> rfl⟩
      · simp only [hs, ite_false, List.append_nil]
        exact ⟨hG, fun c hc => by obtain ⟨m, hm⟩ := h.2 c hc; exact ⟨m, List.mem_cons_of_mem _ hm⟩⟩
    · obtain ⟨hmem, hbig, rd₁, -, hinc⟩ := hb
      obtain ⟨⟨hptr, _, _, ho, -⟩, -⟩ := hbig
      obtain ⟨hrD, hrr⟩ := hsh hptr.not_isScalar hmem
      obtain ⟨L₂, hI, -, hG⟩ := h.incEach_skips (ws := [r])
        (fun x hx => by
          rw [List.mem_singleton] at hx; subst hx; exact ⟨hrD, _, ho, hrr _ ho⟩) hinc
      refine ⟨fun h' => absurd h' hs, fun _ => hptr.not_isScalar, L₂, by simpa [hs] using hI,
        fun h' => absurd hmem h', ?_⟩
      simp only [hs, ite_false]
      have e : (fun c => held c + [r].count c) = fun c => held c + single r c :=
        funext fun c => by rw [count_singleton_single]
      rwa [e] at hG

/-- A `Nat` result (`NatResultFrom`) as one step: `BigResult.globalInv`,
by whether the result word is a tagged scalar (it is exactly when the
value is small). -/
theorem NatResultFrom.globalInv {share : List Nat} {n : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hsh : ¬ IsScalar r → r ∈ share → r ∉ D ∧ ∀ o, V.heap r = some o → RcRange o.1.rc)
    (hr : NatResultFrom share E n V rd (.ok (r, V', rd'))) :
    ∃ L₂, IncEachSkips V.heap (if IsScalar r then [] else [r]) L₂ ∧ (r ∉ share → L₂ = []) ∧
      GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) (L ++ L₂) D := by
  obtain ⟨h1, h2, L₂, hI, hn, hG⟩ := BigResult.globalInv (small := SmallNat n) (w := box n) h hext hsh hr
  by_cases hs : SmallNat n
  · have hsc : IsScalar r := h1 hs ▸ box_isScalar n
    simp only [hs, hsc, ite_true] at hI hG ⊢; exact ⟨L₂, hI, hn, hG⟩
  · have hsc := h2 hs
    simp only [hs, hsc, ite_false] at hI hG ⊢; exact ⟨L₂, hI, hn, hG⟩

/-- An `Int` result (`IntResultFrom`), as `NatResultFrom.globalInv`. -/
theorem IntResultFrom.globalInv {share : List Nat} {i : Int} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hsh : ¬ IsScalar r → r ∈ share → r ∉ D ∧ ∀ o, V.heap r = some o → RcRange o.1.rc)
    (hr : IntResultFrom share E i V rd (.ok (r, V', rd'))) :
    ∃ L₂, IncEachSkips V.heap (if IsScalar r then [] else [r]) L₂ ∧ (r ∉ share → L₂ = []) ∧
      GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) (L ++ L₂) D := by
  unfold IntResultFrom at hr
  obtain ⟨h1, h2, L₂, hI, hn, hG⟩ := BigResult.globalInv h hext hsh hr
  by_cases hs : SmallInt i
  · have hsc : IsScalar r := h1 hs ▸ box_isScalar _
    simp only [hs, hsc, ite_true] at hI hG ⊢; exact ⟨L₂, hI, hn, hG⟩
  · have hsc := h2 hs
    simp only [hs, hsc, ite_false] at hI hG ⊢; exact ⟨L₂, hI, hn, hG⟩

/-- A fresh `Nat` result: no entry added. -/
theorem NatResult.globalInv {n : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hr : NatResult E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨L₂, -, hn, hG⟩ := NatResultFrom.globalInv h hext (fun _ hm => by simp at hm) hr
  rw [hn (by simp), List.append_nil] at hG; exact hG

/-- A fresh `Int` result: no entry added. -/
theorem IntResult.globalInv {i : Int} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hr : IntResult E i V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨L₂, -, hn, hG⟩ := IntResultFrom.globalInv h hext (fun _ hm => by simp at hm) hr
  rw [hn (by simp), List.append_nil] at hG; exact hG

/-- A fresh object `o` at `r` (count 1) whose references the thread
holds and moves into it (`NewObj`), as one step: no entry added. -/
theorem NewObj.globalInv {o : Obj} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hrc : o.1.rc = 1)
    (hms : ∀ c, o.2.refs.count c ≤ held c) (hn : NewObj E o V rd r V' rd') :
    V.heap r = none ∧ GlobalInv V' (fun c => held c + single r c - o.2.refs.count c) L D := by
  obtain ⟨hf, rd₁, -, -, -, rfl⟩ := hn
  have hrn : V.heap r = none := hf.heap_none hext
  have hG := h.1.fillFresh hrn o (by rw [hrc]; decide) (ws := []) (ms := o.2.refs) (by simp)
    (by simp) hms
  exact ⟨hrn, by simpa [AllocView.addObj] using hG, fun c hc => by
    obtain ⟨m, hm⟩ := h.2 c hc; exact ⟨m, List.mem_cons_of_mem _ hm⟩⟩

/-- A fresh string result (`StringResult`): no entry added. -/
theorem StringResult.globalInv {s : String} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hr : StringResult E s V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + single r c) L D := by
  obtain ⟨cap, -, hn⟩ := hr
  have hrefs : (strObj cap s).2.refs = [] := by simp [strObj, ObjBody.refs, ObjBody.fields]
  have := (NewObj.globalInv h hext rfl (by simp [hrefs]) hn).2
  simpa [hrefs] using this

end Results

/-! ## The operations -/

section Ops

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {E : RuntimeEnv A} {r : Nat}

/-- A small result returned with nothing changed is a fresh result. -/
theorem NatResult.of_box_eq {n : Nat} (hs : SmallNat n)
    (h : (Outcome.ok (r, V', rd') : Outcome (Nat × AllocView × ByteReader)) = .ok (box n, V, rd)) :
    NatResult E n V rd (.ok (r, V', rd')) := by
  rw [h]; exact NatResult.of_box hs

theorem BigUInt64ToNat.globalInv {n : UInt64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : BigUInt64ToNat E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext hn.2

theorem BigUSizeToNat.globalInv {n : UInt64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : BigUSizeToNat E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext hn.2

theorem UInt64ToNat.globalInv {n : UInt64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : UInt64ToNat E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  simp only [UInt64ToNat] at hn
  split at hn
  · exact NatResult.globalInv (E := E) h hext (NatResult.of_box_eq ‹_› hn)
  · exact NatResult.globalInv h hext hn.2

theorem USizeToNat.globalInv {n : UInt64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : USizeToNat E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (usizeToNat_result hn)

theorem BigInt64ToInt.globalInv {n : Int64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : BigInt64ToInt E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  IntResult.globalInv h hext hn

theorem Int64ToInt.globalInv {n : Int64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : Int64ToInt E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  IntResult.globalInv h hext (int64ToInt_result hn)

/-- A binary `lean_nat_big_*` call (`NatBigOp`, the add, sub, mul and
the bitwise operations among them): the result's reference, and, when
the result may be the first argument (`mayShare`, which, returned as a big number, is then not
being deleted, at a count in `m_rc`'s range), that argument's
increment's skips. -/
theorem NatBigOp.globalInv {f : Nat → Nat → Nat} {mayShare : Bool} {a1 a2 : Nat}
    (h : GlobalInv V held L D) (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (ha1 : mayShare → r = a1 → ¬ IsScalar a1 → a1 ∉ D ∧ ∀ o, V.heap a1 = some o → RcRange o.1.rc)
    (hn : NatBigOp f mayShare E a1 a2 V rd (.ok (r, V', rd'))) :
    ∃ L₂, IncEachSkips V.heap (if IsScalar r then [] else [r]) L₂ ∧ (r ≠ a1 → L₂ = []) ∧
      GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) (L ++ L₂) D := by
  obtain ⟨n1, n2, -, -, hr⟩ := hn
  obtain ⟨L₂, hI, hne, hG⟩ := NatResultFrom.globalInv h hext (fun hns hm => by
    cases mayShare
    · simp at hm
    · simp only [ite_true, List.mem_singleton] at hm; subst hm; exact ha1 rfl rfl hns) hr
  exact ⟨L₂, hI, fun h' => hne (by cases mayShare <;> simp [h']), hG⟩

/-- A binary `lean_int_big_*` call (`IntBigOp`), as `NatBigOp.globalInv`. -/
theorem IntBigOp.globalInv {f : Int → Int → Int} {mayShare : Bool} {a1 a2 : Nat}
    (h : GlobalInv V held L D) (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (ha1 : mayShare → r = a1 → ¬ IsScalar a1 → a1 ∉ D ∧ ∀ o, V.heap a1 = some o → RcRange o.1.rc)
    (hn : IntBigOp f mayShare E a1 a2 V rd (.ok (r, V', rd'))) :
    ∃ L₂, IncEachSkips V.heap (if IsScalar r then [] else [r]) L₂ ∧ (r ≠ a1 → L₂ = []) ∧
      GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) (L ++ L₂) D := by
  obtain ⟨i1, i2, -, -, hr⟩ := hn
  obtain ⟨L₂, hI, hne, hG⟩ := IntResultFrom.globalInv h hext (fun hns hm => by
    cases mayShare
    · simp at hm
    · simp only [ite_true, List.mem_singleton] at hm; subst hm; exact ha1 rfl rfl hns) hr
  exact ⟨L₂, hI, fun h' => hne (by cases mayShare <;> simp [h']), hG⟩

/-- `lean_nat_big_div`: `box 0` for a zero divisor, else a fresh result. -/
theorem NatBigDiv.globalInv {a1 a2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatBigDiv E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨n1, n2, -, -, hr⟩ := hn
  split at hr
  · exact NatResult.globalInv (E := E) (n := 0) h hext (NatResult.of_box_eq (by decide) hr)
  · exact NatResult.globalInv h hext hr

/-- `lean_nat_big_mod`: for a zero divisor the first argument with one
`lean_inc` (a big number, since the call has a big argument), otherwise
a result that may be the first argument. Either way the result's
reference, and the increment's skips when the result is the first
argument. -/
theorem NatBigMod.globalInv {a1 a2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hbig : ¬ (IsScalar a1 ∧ IsScalar a2))
    (ha1 : r = a1 → ¬ IsScalar a1 → a1 ∉ D ∧ ∀ o, V.heap a1 = some o → RcRange o.1.rc)
    (hn : NatBigMod E a1 a2 V rd (.ok (r, V', rd'))) :
    ∃ L₂, IncEachSkips V.heap (if IsScalar r then [] else [r]) L₂ ∧ (r ≠ a1 → L₂ = []) ∧
      GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) (L ++ L₂) D := by
  obtain ⟨n1, n2, h1, h2, hr⟩ := hn
  split at hr
  · next hz =>
    subst hz
    obtain ⟨V₁, rd₁, he, hinc⟩ := hr
    cases he
    have hs2 : IsScalar a2 := h2.isScalar_iff.mpr (by decide)
    have hs1 : ¬ IsScalar r := fun hs => hbig ⟨hs, hs2⟩
    have hbn := (IsNat.big (mt h1.isScalar_iff.mpr hs1)).mp h1
    obtain ⟨⟨-, _, _, ho, -⟩, -⟩ := hbn
    obtain ⟨L₂, hI, -, hG⟩ := h.incEach_skips (ws := [r])
      (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact ⟨(ha1 rfl hs1).1, _, ho, (ha1 rfl hs1).2 _ ho⟩) hinc
    have e : (fun c => held c + [r].count c) = fun c => held c + single r c :=
      funext fun c => by rw [count_singleton_single]
    rw [e] at hG
    simp only [hs1, ite_false]
    exact ⟨L₂, hI, fun h' => absurd rfl h', hG⟩
  · obtain ⟨L₂, hI, hne, hG⟩ := NatResultFrom.globalInv h hext (fun hns hm => by
      rw [List.mem_singleton] at hm; subst hm; exact ha1 rfl hns) hr
    exact ⟨L₂, hI, fun h' => hne (by simp [h']), hG⟩

/-- `lean_nat_add`: a fresh result. -/
theorem NatAdd.globalInv {a1 a2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatAdd E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  simp only [NatAdd] at hn
  split at hn
  · exact NatResult.globalInv h hext (usizeToNat_result hn)
  · obtain ⟨n1, n2, -, -, hr⟩ := hn
    exact NatResult.globalInv h hext hr

theorem NatBigSucc.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatBigSucc E a V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨n, -, hr⟩ := hn; exact NatResult.globalInv h hext hr

theorem NatSucc.globalInv {a n : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (ha : IsNat V.heap a n)
    (hn : NatSucc E a V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natSucc_result ha hn)

theorem IntBigNeg.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : IntBigNeg E a V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨i, -, hr⟩ := hn; exact IntResult.globalInv h hext hr

theorem IntNeg.globalInv {a : Nat} {i : Int} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (ha : IsInt V.heap a i)
    (hn : IntNeg E a V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  IntResult.globalInv h hext (intNeg_result ha hn)

theorem NatLand.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatLand E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natLand_result h1 h2 hn)

theorem NatLor.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatLor E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natLor_result h1 h2 hn)

theorem NatLxor.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatLxor E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natLxor_result h1 h2 hn)

theorem NatBigShiftl.globalInv {a1 a2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatBigShiftl E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨n1, n2, -, -, hr⟩ := hn
  split at hr
  · exact NatResult.globalInv (E := E) (n := 0) h hext (NatResult.of_box_eq (by decide) hr)
  · exact NatResult.globalInv h hext hr

theorem NatShiftl.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatShiftl E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natShiftl_result h1 h2 hn)

theorem NatBigShiftr.globalInv {a1 a2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatBigShiftr E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨n1, n2, -, -, hr⟩ := hn
  split at hr
  · exact NatResult.globalInv h hext hr
  · exact NatResult.globalInv (E := E) (n := 0) h hext (NatResult.of_box_eq (by decide) hr)

theorem NatShiftr.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatShiftr E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natShiftr_result h1 h2 hn)

/-- `lean_nat_pow`: an exponent too large for the big path only with a
base of 0 or 1 (`PowOK`'s second half), returned as it is. -/
theorem NatPow.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hok : uintMax < n2 → n1 ≤ 1)
    (hn : NatPow E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  by_cases hle : n2 ≤ uintMax
  · obtain ⟨m1, m2, e1, e2, hr⟩ := hn
    rw [← h2.unique e2] at hr
    simp only [hle, ite_true] at hr
    exact NatResult.globalInv h hext hr
  · exact NatResult.globalInv h hext (natPow_result h1 h2 ⟨fun h' => absurd h' hle, hok⟩ hn)

/-- `lean_nat_gcd`: a result that may be either argument (the one
returned then not being deleted, at a count in `m_rc`'s range), with its
increment's skips. -/
theorem NatGcd.globalInv {a1 a2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hsh : ¬ IsScalar r → r ∈ [a1, a2] → r ∉ D ∧ ∀ o, V.heap r = some o → RcRange o.1.rc)
    (hn : NatGcd E a1 a2 V rd (.ok (r, V', rd'))) :
    ∃ L₂, IncEachSkips V.heap (if IsScalar r then [] else [r]) L₂ ∧ (r ∉ [a1, a2] → L₂ = []) ∧
      GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) (L ++ L₂) D := by
  have ⟨_, _, h1, h2, _⟩ := hn
  exact NatResultFrom.globalInv h hext hsh (natGcd_result h1 h2 hn)

theorem CstrToNat.globalInv {p : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : CstrToNat E p V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨bs, -, hr⟩ := hn; exact NatResult.globalInv h hext hr

theorem CstrToInt.globalInv {p : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : CstrToInt E p V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨bs, -, hr⟩ := hn; exact IntResult.globalInv h hext hr

/-- `lean_nat_big_to_decimal` (`Nat.repr` of a big number): a fresh
string. -/
theorem NatBigToDecimal.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatBigToDecimal E a V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + single r c) L D := by
  obtain ⟨n, -, hr⟩ := hn; exact StringResult.globalInv h hext hr

theorem NatOverflowMul.globalInv {n1 n2 : UInt64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : NatOverflowMul E n1 n2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext hn

theorem NatMul.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatMul E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natMul_result h1 h2 hn)

theorem NatDivExact.globalInv {a1 a2 n1 n2 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (hn : NatDivExact E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  NatResult.globalInv h hext (natDivExact_result h1 h2 hn)

theorem IntDivExact.globalInv {a1 a2 : Nat} {i1 i2 : Int} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsInt V.heap a1 i1)
    (h2 : IsInt V.heap a2 i2) (hn : IntDivExact E a1 a2 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  IntResult.globalInv h hext (intDivExact_result h1 h2 hn)

/-- `lean_nat_pow_mod`: for a zero modulus `lean_nat_pow`'s condition. -/
theorem NatPowMod.globalInv {a1 a2 a3 n1 n2 n3 : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (h1 : IsNat V.heap a1 n1)
    (h2 : IsNat V.heap a2 n2) (h3 : IsNat V.heap a3 n3) (hok : n3 = 0 → uintMax < n2 → n1 ≤ 1)
    (hn : NatPowMod E a1 a2 a3 V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D := by
  obtain ⟨m1, m2, m3, e1, e2, e3, hr⟩ := hn
  rw [← h3.unique e3] at hr
  split at hr
  · next h0 => exact NatPow.globalInv h hext h1 h2 (hok h0) hr
  · split at hr
    · exact NatResult.globalInv (E := E) (n := 0) h hext (NatResult.of_box_eq (by decide) hr)
    · exact NatResult.globalInv h hext hr

theorem BigSizeTToInt.globalInv {n : UInt64} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : BigSizeTToInt E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  IntResult.globalInv h hext hn

theorem BigIntToInt.globalInv {n : Int32} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hn : BigIntToInt E n V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c + if IsScalar r then 0 else single r c) L D :=
  IntResult.globalInv h hext hn

/-! ### Operations that change nothing -/

theorem NatBigCmp.globalInv {rel : Nat → Nat → Bool} {a1 a2 : Nat} {b : Bool}
    (h : GlobalInv V held L D) (hn : NatBigCmp rel a1 a2 V rd (.ok (b, V', rd'))) :
    GlobalInv V' held L D := by
  obtain ⟨-, -, -, -, -, rfl, -⟩ := hn; exact h

theorem NatDecEq.globalInv {a1 a2 : Nat} {b : Bool} (h : GlobalInv V held L D)
    (hn : NatDecEq a1 a2 V rd (.ok (b, V', rd'))) : GlobalInv V' held L D := by
  simp only [NatDecEq] at hn
  split at hn
  · cases hn; exact h
  · exact NatBigCmp.globalInv h hn

theorem NatDecLt.globalInv {a1 a2 : Nat} {b : Bool} (h : GlobalInv V held L D)
    (hn : NatDecLt a1 a2 V rd (.ok (b, V', rd'))) : GlobalInv V' held L D := by
  simp only [NatDecLt] at hn
  split at hn
  · cases hn; exact h
  · exact NatBigCmp.globalInv h hn

theorem NatDecLe.globalInv {a1 a2 : Nat} {b : Bool} (h : GlobalInv V held L D)
    (hn : NatDecLe a1 a2 V rd (.ok (b, V', rd'))) : GlobalInv V' held L D := by
  simp only [NatDecLe] at hn
  split at hn
  · cases hn; exact h
  · exact NatBigCmp.globalInv h hn

theorem IntBigCmp.globalInv {rel : Int → Int → Bool} {a1 a2 : Nat} {b : Bool}
    (h : GlobalInv V held L D) (hn : IntBigCmp rel E a1 a2 V rd (.ok (b, V', rd'))) :
    GlobalInv V' held L D := by
  obtain ⟨-, -, -, -, -, rfl, -⟩ := hn; exact h

theorem NatLog2.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hn : NatLog2 a V rd (.ok (r, V', rd'))) : GlobalInv V' held L D := by
  obtain ⟨_, -, he⟩ := hn; cases he; exact h

theorem NatTrailingZeros.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hn : NatTrailingZeros a V rd (.ok (r, V', rd'))) : GlobalInv V' held L D := by
  obtain ⟨_, -, he⟩ := hn; cases he; exact h

theorem IntTrailingZeros.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hn : IntTrailingZeros a V rd (.ok (r, V', rd'))) : GlobalInv V' held L D := by
  obtain ⟨_, -, he⟩ := hn; cases he; exact h

theorem NatSizeInBytes.globalInv {a : Nat} {n : UInt64} (h : GlobalInv V held L D)
    (hn : NatSizeInBytes a V rd (.ok (n, V', rd'))) : GlobalInv V' held L D := by
  obtain ⟨_, -, he⟩ := hn; cases he; exact h

theorem NatBigHash.globalInv {a : Nat} {k : UInt64} (h : GlobalInv V held L D)
    (hn : NatBigHash a V rd (.ok (k, V', rd'))) : GlobalInv V' held L D := by
  obtain ⟨_, -, he⟩ := hn; cases he; exact h

theorem NatHash.globalInv {a : Nat} {k : UInt64} (h : GlobalInv V held L D)
    (hn : NatHash a V rd (.ok (k, V', rd'))) : GlobalInv V' held L D := by
  simp only [NatHash] at hn
  split at hn
  · cases hn; exact h
  · exact NatBigHash.globalInv h hn

theorem IntBigNonneg.globalInv {a : Nat} {b : Bool} (h : GlobalInv V held L D)
    (hn : IntBigNonneg a V rd (.ok (b, V', rd'))) : GlobalInv V' held L D := by
  obtain ⟨_, -, he⟩ := hn; cases he; exact h

theorem IntDecNonneg.globalInv {a : Nat} {b : Bool} (h : GlobalInv V held L D)
    (hn : IntDecNonneg a V rd (.ok (b, V', rd'))) : GlobalInv V' held L D := by
  simp only [IntDecNonneg] at hn
  split at hn
  · cases hn; exact h
  · exact IntBigNonneg.globalInv h hn

theorem IntToInt.globalInv {n : Int32} (h : GlobalInv V held L D)
    (hn : IntToInt n V rd (.ok (r, V', rd'))) : GlobalInv V' held L D := by
  cases hn; exact h

/-! ### Conversions that consume an owned argument -/

/-- `lean_nat_to_int(a)`, consuming `a`: a tagged scalar is its own `Int`
when small, else a fresh `Int`; a big `Nat`, which the thread holds, is
returned as it is, its reference passed on to the result. No entry
added. -/
theorem NatToInt.globalInv {a : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (ha : ¬ IsScalar a → 1 ≤ held a)
    (hn : NatToInt E a V rd (.ok (r, V', rd'))) :
    GlobalInv V' (fun c => held c - (if IsScalar a then 0 else single a c) +
      (if IsScalar r then 0 else single r c)) L D := by
  simp only [NatToInt] at hn
  split at hn
  · next hsa =>
    split at hn
    · cases hn; simpa [hsa] using h
    · simpa [hsa] using IntResult.globalInv h hext hn
  · next hsa =>
    obtain ⟨hra, hV, -⟩ : r = a ∧ V' = V ∧ rd' = rd := by
      simp only [Outcome.ok.injEq, Prod.mk.injEq] at hn; exact ⟨hn.1, hn.2.1, hn.2.2⟩
    subst hra hV
    have e : (fun c => held c - single r c + single r c) = held := funext fun c => by
      by_cases hc : c = r
      · subst hc; have := ha hsa; simp only [single_self]; omega
      · simp [single_ne hc]
    simpa [hsa, e] using h

/-- `lean_big_int_to_nat(a)`, consuming the big `Int` `a` (which the
thread holds): a small result drops `a` (`DropSkips`, in the drop's
ledger condition, asked only where the result is small), a big one
returns `a` as it is, with no entry added. -/
theorem BigIntToNat.globalInv {a : Nat} (h : GlobalInv V held L D) (ha : 1 ≤ held a)
    (hna : ¬ IsScalar a)
    (hL : ∀ i, IsInt V.heap a i → SmallNat i.toNat → DropLedgerOK L V.heap a)
    (hn : BigIntToNat a V rd (.ok (r, V', rd'))) :
    ∃ L₂, (IsScalar r → DropSkips V.heap V'.heap a L₂) ∧ (¬ IsScalar r → r = a ∧ L₂ = []) ∧
      GlobalInv V' (fun c => held c + (if IsScalar r then 0 else single r c) - single a c)
        (L ++ L₂) D := by
  obtain ⟨i, hi, hn⟩ := hn
  split at hn
  · next hsm =>
    obtain ⟨V₁, rd₁, he, hd⟩ := hn
    cases he
    obtain ⟨L₂, hD₂, -, hG⟩ := h.decRef_skips ha (fun F H' hD => (hL i hi hsm).deletion hD) hd
    have hs := box_isScalar i.toNat
    exact ⟨L₂, fun _ => hD₂, fun h' => absurd hs h', by simpa [hs] using hG⟩
  · cases hn
    exact ⟨[], fun h' => absurd h' hna, fun _ => ⟨rfl, rfl⟩, by simpa [hna] using h⟩

/-- `lean_int_to_nat(a)`, consuming `a`: a tagged scalar is returned as it
is; a big `Int` as `BigIntToNat.globalInv`. -/
theorem IntToNat.globalInv {a : Nat} (h : GlobalInv V held L D)
    (ha : ¬ IsScalar a → 1 ≤ held a ∧
      ∀ i, IsInt V.heap a i → SmallNat i.toNat → DropLedgerOK L V.heap a)
    (hn : IntToNat a V rd (.ok (r, V', rd'))) :
    ∃ L₂, (IsScalar a → r = a ∧ L₂ = []) ∧
      (¬ IsScalar a → (IsScalar r → DropSkips V.heap V'.heap a L₂) ∧ (¬ IsScalar r → r = a ∧ L₂ = [])) ∧
      GlobalInv V' (fun c => held c + (if IsScalar r then 0 else single r c) -
        (if IsScalar a then 0 else single a c)) (L ++ L₂) D := by
  simp only [IntToNat] at hn
  split at hn
  · next hsa =>
    cases hn
    exact ⟨[], fun _ => ⟨rfl, rfl⟩, fun h' => absurd hsa h', by simpa [hsa] using h⟩
  · next hsa =>
    obtain ⟨hh, hL⟩ := ha hsa
    obtain ⟨L₂, h1, h2, hG⟩ := BigIntToNat.globalInv h hh hsa hL hn
    exact ⟨L₂, fun h' => absurd h' hsa, fun _ => ⟨h1, h2⟩, by simpa [hsa] using hG⟩

end Ops

/-! ### `lean_decode_decimal_lit` -/

section Decode

variable {V V' : AllocView} {rd rd' : ByteReader} {held : Nat → Nat} {L : List InFlight}
  {D : List Nat} {E : RuntimeEnv A} {r : Nat}

/-- Two objects with the same body and `m_other` field have the same
extent (the extent reads no other header field). -/
theorem Obj.extent_eq_of {o o' : Obj} (hb : o'.2 = o.2) (ho : o'.1.other = o.1.other) :
    o'.extent = o.extent := by
  obtain ⟨h', b'⟩ := o'
  obtain ⟨h, b⟩ := o
  simp only at hb ho; subst hb
  cases b' <;> simp [Obj.extent, ObjHdr.elemSize, ho]

/-- A drop keeps every object at least a header long: it only changes
counts and frees. -/
theorem DecRef.extent_ge {a : Nat} (h : DecRef a V rd (.ok (V', rd')))
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) :
    ∀ c o, V'.heap c = some o → 8 ≤ o.extent := fun c o' ho' => by
  obtain ⟨o, ho, hb, -, hother⟩ := h.sub c o' ho'
  rw [Obj.extent_eq_of hb hother]; exact hext c o ho

/-- A fresh `Nat` result adds at most the result's object, at an address
with none before, at least a header long. -/
theorem NatResult.heap {n : Nat} (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hr : NatResult E n V rd (.ok (r, V', rd'))) :
    (∀ c o, V.heap c = some o → V'.heap c = some o) ∧
      ∀ c o, V'.heap c = some o → V.heap c = some o ∨ 8 ≤ o.extent := by
  simp only [NatResultFrom, BigResult] at hr
  split at hr
  · obtain ⟨-, rfl, -⟩ := hr
    exact ⟨fun _ _ h => h, fun _ _ h => .inl h⟩
  · rcases hr with ⟨-, other, cap, -, hf, rd₁, -, -, -, rfl⟩ | ⟨hm, -⟩
    · have hrn : V.heap r = none := hf.heap_none hext
      refine ⟨fun c o hc => ?_, fun c o hc => ?_⟩
      · have hcr : c ≠ r := fun e => by rw [e, hrn] at hc; cases hc
        simp [AllocView.addObj, LeanHeap.set, hcr, hc]
      · by_cases hcr : c = r
        · subst hcr
          simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hc
          subst hc; right; simp only [bigObj, Obj.extent, Layout.sarrayDataOff]; omega
        · left; simpa [AllocView.addObj, LeanHeap.set, hcr] using hc
    · simp at hm

/-- `lean_decode_decimal_lit` (`DecodeDecimalLit`), consuming the string
`s` the thread holds: the string is dropped (the contract's own drop,
`DecRef s` from the view before the call, with `DropSkips`'s entries, in
the drop's ledger condition; the objects it leaves survive the call), then, for a literal,
a fresh `Nat` moved into a fresh `Option.some` constructor, which the
thread holds; for none, `box 0`. -/
theorem DecodeDecimalLit.globalInv {s : Nat} (h : GlobalInv V held L D)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent) (hs : 1 ≤ held s)
    (hL : DropLedgerOK L V.heap s) (hn : DecodeDecimalLit E s V rd (.ok (r, V', rd'))) :
    ∃ L₂ V₁ rd₀ rd₁, DecRef s V rd₀ (.ok (V₁, rd₁)) ∧ DropSkips V.heap V₁.heap s L₂ ∧
      (∀ c o, V₁.heap c = some o → V'.heap c = some o) ∧
      GlobalInv V' (fun c => held c + (if IsScalar r then 0 else single r c) - single s c)
        (L ++ L₂) D := by
  obtain ⟨str, -, hm⟩ := hn
  split at hm
  · obtain ⟨rfl, hd⟩ := hm
    obtain ⟨L₂, hD, -, hG⟩ := h.decRef_skips hs (fun F H' hD => hL.deletion hD) hd
    exact ⟨L₂, V', rd, rd', hd, hD, fun _ _ h => h, by simpa [box_isScalar] using hG⟩
  · obtain ⟨rd₀, V₁, rd₁, -, hd, w, V₂, rd₂, hres, hobj⟩ := hm
    obtain ⟨L₂, hD, -, hG₁⟩ := h.decRef_skips hs (fun F H' hD => hL.deletion hD) hd
    have hext₁ := hd.extent_ge hext
    have hG₂ := NatResult.globalInv hG₁ hext₁ hres
    obtain ⟨hsub₂, hext₂'⟩ := NatResult.heap hext₁ hres
    have hext₂ : ∀ c o, V₂.heap c = some o → 8 ≤ o.extent := fun c o hc =>
      (hext₂' c o hc).elim (hext₁ c o) id
    have hrefs : ∀ c, (ctorObj 1 [w]).2.refs.count c = if IsScalar w then 0 else single w c :=
      fun c => by
        by_cases hw : IsScalar w
        · simp [ctorObj, ObjBody.refs, ObjBody.fields, hw]
        · simp only [ctorObj, ObjBody.refs, ObjBody.fields, hw, ite_false]
          simp [hw, count_singleton_single]
    have hfr := hobj.1
    have hrn : V₂.heap r = none := hfr.heap_none hext₂
    have hrs : ¬ IsScalar r := by have := hfr.2.2.1.2.1; unfold IsScalar; omega
    obtain ⟨-, hG⟩ := NewObj.globalInv hG₂ hext₂ rfl (fun c => by rw [hrefs]; split <;> omega) hobj
    obtain ⟨-, rd₃, -, -, -, rfl⟩ := hobj
    refine ⟨L₂, V₁, rd₀, rd₁, hd, hD, fun c o hc => ?_, ?_⟩
    · have hc₂ := hsub₂ c o hc
      have hcr : c ≠ r := fun e => by rw [e, hrn] at hc₂; cases hc₂
      simp [AllocView.addObj, LeanHeap.set, hcr, hc₂]
    · have e : (fun c => held c - single s c + (if IsScalar w then 0 else single w c) + single r c -
            (ctorObj 1 [w]).2.refs.count c) =
          fun c => held c + (if IsScalar r then 0 else single r c) - single s c := funext fun c => by
        rw [hrefs]; simp only [hrs, ite_false, single]
        by_cases hcs : c = s <;> by_cases hcr : c = r <;> simp only [hcs, hcr, ite_true, ite_false] <;>
          (try subst hcs) <;> split <;> omega
      rw [← e]; exact hG

end Decode

end LeanObjectModel
