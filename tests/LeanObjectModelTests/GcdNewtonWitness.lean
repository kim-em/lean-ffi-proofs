/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.GlobalInv
import LeanObjectModelTests.GcdWitness

/-!
# A full-trace witness for the gcd call's Newton path (GCD-TRACE-NEWTON)

`lean_nat_gcd x y` at `x = 2 ^ 49151` and `y = 2 ^ 24575`: the divisor has
24576 bits and the dividend 24576 more, so the division is Newton's
(`gcdNewton`). Its finish is `.down` or `.up`, without fixing which: the
estimate's branch is not `.fallback` (`gcdFinOf_ne_fallback`, the dividend
fitting), and each of the two branches gives a word and a trace. Nothing
here evaluates `gcdFinOf`, `recip` or `divModNewton`.

The trace (`trace`) holds at any scratch capacities and addresses meeting
`Place`; `Place.exists` gives one admissible layout, and `trace_inst` and
`trace_3080` instantiate it. On it, `embed` and `charged` are the
library's `GcdTraceOn.embed_disc` and `GcdTraceOn.holders_charged`, and
the charged count is not vacuous: `holder₃` and `holder₂₂` charge the
live pairs' slots at their adoptions, `charged₈` pins the count inside
the division at exactly `4`, and `charged₈_short` rejects a log one
retain short.
-/

namespace LeanObjectModelTests.GcdNewtonWitness

open LeanObjectModel
open LeanObjectModelTests.GlobalInv (heldOf Check UnrefCheck globalCount_of_check)
open LeanObjectModelTests.GcdWitness (gC gW gS readerOf_swap ViewCheck wf_of notSealed frees_gen
  gsH rsH heldB heldB_head heldB_ne heldB_os heldB_out heldB_ext
  heldB_inc heldB_dec heldB_swap rcBytes_img countWord0 rcUpdate0 inc_env0 dec_env0 objAt_img
  noWE stQH stQ_zero own_allocH own_primH keeps_ofH rawKept_of keepsBut_of mineTok_raw
  publish_ofList retire_ofList lookup_cons_ne pad_pair priv_allocG priv_adoptG apart_of)
open LeanObjectModelTests.DecWitness (heldOf_cons_ne heldOf_cons_self heldOf_not_mem)

private abbrev A : AddrProfile := .aarch64_va48

set_option exponentiation.threshold 65536

/-! ## The values -/

/-- The dividend and the divisor. -/
def xV : Nat := 2 ^ 49151
def yV : Nat := 2 ^ 24575

theorem bitLen_pow (k : Nat) : gcdBitLen (2 ^ k) = k + 1 := by
  unfold gcdBitLen
  simp only [Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k), ↓reduceIte, Nat.log2_two_pow]

theorem bitLen_x : gcdBitLen xV = 49152 := bitLen_pow 49151
theorem bitLen_y : gcdBitLen yV = 24576 := bitLen_pow 24575

theorem digitCount_pow (k : Nat) : digitCount (2 ^ k) = k / 64 + 1 := by
  unfold digitCount
  simp only [Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k), ↓reduceIte, Nat.log2_two_pow]

theorem x_mod_y : xV % yV = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by decide))

theorem x_div_y : xV / yV = 2 ^ 24576 := by
  rw [show xV = yV * 2 ^ 24576 from by unfold xV yV; rw [← Nat.pow_add]]
  exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)

theorem y_ne : yV ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)

/-- **Newton's division**: the divisor has 24576 bits, the dividend 24576
more. -/
theorem newton : gcdNewton xV yV := by
  unfold gcdNewton; rw [bitLen_x, bitLen_y]; decide

/-- **The dividend fits**: its `2 * limbs + 8` digits' bytes within
`maxBytes`, on either platform. -/
theorem fit : (2 * decLimbs xV + 8) * 8 ≤ Lean.Runtime.Big.maxBytes := by
  unfold decLimbs
  rw [show digitCount xV = 49151 / 64 + 1 from digitCount_pow 49151, Lean.Runtime.Big.maxBytes_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-- **The finish is `.down` or `.up`**, by proof: not `.fallback`
(`gcdFinOf_ne_fallback`). -/
theorem label : gcdFinOf xV yV = .down ∨ gcdFinOf xV yV = .up := by
  have h := gcdFinOf_ne_fallback newton fit
  generalize gcdFinOf xV yV = f at h ⊢
  cases f <;> simp_all

/-! ## The skeleton and the word -/

/-- The finish's two drops, in the branch's order. -/
def finActs : GcdFin → List GcdAct
  | .up => [.dec .divX .whole, .dec .divY .whole]
  | _ => [.dec .divY .whole, .dec .divX .whole]

/-- The finish's two drop events, in the branch's order. -/
def finEvs : GcdFin → List GcdEv
  | .up => [.finDropX .opA, .finDropY .opB]
  | _ => [.finDropY .opB, .finDropX .opA]

/-- The word, at the finish `f`: the operands' retains, the state's
adoption; the iteration: the state's retirement and free, the loop's
retain of the divisor, Newton's, `recip`'s retain, truncation drop and
drop after its child, the finish's drops, the result bound, retired, the
quotient freed, slot 0 written, re-adopted; the exit. -/
def word (f : GcdFin) : List GcdAct :=
  [.inc .refA .skip, .inc .refB .skip, .adoptState, .retireState, .freeState,
    .inc .divY .skip, .inc .divY .skip, .inc .divY .skip, .dec .divY .whole, .dec .divY .whole] ++
  finActs f ++
  [.bindRes, .retireRes, .dec .quot .free, .initSlot0, .readopt, .inc .st0 .skip, .retireFinal,
    .dec .fin0 .whole, .retireZero, .linkZero, .freeFinal, .freeZero]

/-- The skeleton's events at the finish `f`. -/
def evs (f : GcdFin) : List GcdEv :=
  [.retainOp .opA, .retainOp .opB, .adoptState, .retireState, .freeState, .retainDiv .opB,
    .retainNewton .opB, .recipRetain .opB, .recipTrunc .opB, .recipDrop .opB, .finGuard f] ++
  finEvs f ++
  [.publishScratch, .retireResult, .dropQuot, .initSlot0, .readoptResult, .retainResult .opB,
    .retireFinal, .dropFinal0 .opB, .retireZero, .linkZero, .freeFinal, .freeZero]

theorem not_small_x : ¬ SmallNat xV := by unfold SmallNat; decide
theorem not_small_y : ¬ SmallNat yV := by unfold SmallNat; decide

/-- `recip`'s events on the divisor at precision 24577: a retain for its
child at 12289, which truncates, and the drop after. The proof decides
`gcdRecipEvs` on literal bit lengths; it never evaluates `recip`. -/
theorem recip_evs : gcdRecipEvs .opB 24576 64 24577 = [.recipRetain .opB, .recipTrunc .opB, .recipDrop .opB] := by
  decide

/-- The division's events at the estimate's branch. -/
theorem div_evs {f : GcdFin} (hf : gcdFinOf xV yV = f) (hdu : f = .down ∨ f = .up) :
    gcdDivEvs .opA .opB xV yV [gcdFinOf xV yV] =
      (.retainNewton .opB :: [.recipRetain .opB, .recipTrunc .opB, .recipDrop .opB] ++
        (.finGuard f :: finEvs f ++ [.publishScratch]), .done, .scratch, []) := by
  simp only [gcdDivEvs, newton, ↓reduceIte]
  rw [show gcdBitLen xV - gcdBitLen yV + 1 = 24577 by rw [bitLen_x, bitLen_y],
    bitLen_y, recip_evs, hf]
  rcases hdu with rfl | rfl <;> rfl

/-- The exit, from the state `[y, 0]`. -/
theorem loop_exit : gcdLoop 2 yV .opB 0 .scratch [] =
    ([.retainResult .opB, .retireFinal, .dropFinal0 .opB, .retireZero, .linkZero, .freeFinal,
      .freeZero], .done) := by
  simp only [gcdLoop, ↓reduceIte, not_small_y, List.append_nil]

/-- **The skeleton**, at the estimate's branch, whichever of `.down` and
`.up` it is. -/
theorem skel {f : GcdFin} (hf : gcdFinOf xV yV = f) (hdu : f = .down ∨ f = .up) :
    gcdSkel 3 xV yV [gcdFinOf xV yV] = (evs f, .done) := by
  simp only [gcdSkel, not_small_x, not_small_y, and_self, ↓reduceIte]
  simp only [gcdLoop, y_ne, ↓reduceIte, div_evs hf hdu, x_mod_y, not_small_y]
  rcases hdu with rfl | rfl <;> rfl

/-- **The word expands the skeleton** at the estimate's branch. -/
theorem expands {f : GcdFin} (hf : gcdFinOf xV yV = f) (hdu : f = .down ∨ f = .up) :
    GcdExpands xV yV [gcdFinOf xV yV] (word f) := by
  refine ⟨3, evs f, skel hf hdu, ?_⟩
  rcases hdu with rfl | rfl <;>
    simp only [evs, finEvs, word, finActs, List.cons_append, List.nil_append]
  · exact .cons (.retainA .skip) <| .cons (.retainB .skip) <| .cons .adoptState <|
      .cons .retireState <| .cons .freeState <| .cons (.retainDiv .skip) <|
      .cons (.retainNewton .skip) <| .cons (.recipRetain .skip) <| .cons (.recipTrunc .whole) <|
      .cons (.recipDrop .whole) <| .cons (.finGuard _) <| .cons (.finDropY .whole) <|
      .cons (.finDropX .whole) <| .cons .publishScratch <| .cons .retireResult <|
      .cons (.dropQuot .free) <| .cons .initSlot0 <| .cons .readoptResult <|
      .cons (.retainResult .skip) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
      .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil
  · exact .cons (.retainA .skip) <| .cons (.retainB .skip) <| .cons .adoptState <|
      .cons .retireState <| .cons .freeState <| .cons (.retainDiv .skip) <|
      .cons (.retainNewton .skip) <| .cons (.recipRetain .skip) <| .cons (.recipTrunc .whole) <|
      .cons (.recipDrop .whole) <| .cons (.finGuard _) <| .cons (.finDropX .whole) <|
      .cons (.finDropY .whole) <| .cons .publishScratch <| .cons .retireResult <|
      .cons (.dropQuot .free) <| .cons .initSlot0 <| .cons .readoptResult <|
      .cons (.retainResult .skip) <| .cons .retireFinal <| .cons (.dropFinal0 .whole) <|
      .cons .retireZero <| .cons .linkZero <| .cons .freeFinal <| .cons .freeZero .nil

/-! ## The objects -/

/-- A big `Nat`'s header: count `rc`, a scalar array of byte elements. -/
def hN (rc : Int) : ObjHdr := ⟨rc, objectCsSz, 1, Layout.tagScalarArray⟩

/-- The bytes of `2 ^ k` in `n` limbs, as `bigNatBytes` lays them out. -/
abbrev powBytes (n k : Nat) : List UInt8 := leBytes (8 * n) (2 ^ k)

/-- The divisor `y` (384 limbs) and the dividend `x` (768), persistent. -/
def yObj : Obj := (hN 0, .sarray 3072 (powBytes 384 24575))
def xObj : Obj := (hN 0, .sarray 6144 (powBytes 768 49151))

abbrev ya : Nat := 0x40
abbrev xa : Nat := 0x1000

/-- The operands of `lean_nat_gcd x y`, the divisor's side `b` tracked. -/
def gN : GcdArgs := ⟨xa, ya, xV, yV, .b⟩

theorem bytes_pow (k : Nat) : bigNatBytes (2 ^ k) = leBytes (8 * (k / 64 + 1)) (2 ^ k) := by
  simp only [bigNatBytes, Layout.bigDigitBytes, digitCount_pow]

/-! ## Probe: the entry's image -/

/-- The entry's heap: both operands. -/
def l₀ : List (Nat × Obj) := [(ya, yObj), (xa, xObj)]

/-- The entry's heap checks, by the kernel (about 1.3 s; the elaborator's
`decide` exceeds its recursion depth on the 9216 bytes). -/
theorem l₀_ok : HeapListOK A l₀ := by decide +kernel

theorem x_enc : xObj.2 = .sarray 6144 (bigNatBytes xV) := by
  unfold xV; rw [bytes_pow]; rfl

theorem y_enc : yObj.2 = .sarray 3072 (bigNatBytes yV) := by
  unfold yV; rw [bytes_pow]; rfl

theorem y_bytes : bigNatBytes yV = powBytes 384 24575 := by unfold yV; rw [bytes_pow]
theorem x_bytes : bigNatBytes xV = powBytes 768 49151 := by unfold xV; rw [bytes_pow]

/-! ## The entry -/

/-- The state pair's header and object: `.ctor [x, y] []`, 24 bytes, at
`0x3000`. -/
def hP : ObjHdr := ⟨1, 24, 2, 0⟩
def pairXY : Obj := (hP, .ctor [xa, ya] [])
abbrev pa : Nat := 0x3000

/-- The view: both operands in their blocks, the pair's block pending. -/
def V₀ : AllocView := ⟨.ofList l₀, [(pa, 24)], [(ya, yObj.extent), (xa, xObj.extent)]⟩

/-- The bytes: the operands encoded, the pair's initialization already
written in its raw block. -/
def l₁ : List (Nat × Obj) := [(ya, yObj), (xa, xObj), (pa, pairXY)]
def rd₀ : ByteReader := readerOf l₁

/-- The protected objects and the caller's holdings: both operands, one
reference each. -/
abbrev Q : Nat → Prop := fun q => q = ya ∨ q = xa
abbrev hf : Nat → Nat := heldOf [(ya, 1), (xa, 1)]

/-- The blocks of the operands. -/
abbrev B₀ : List (Nat × Nat) := [(ya, yObj.extent), (xa, xObj.extent)]
abbrev bP : Nat × Nat := (pa, 24)

/-- The trace's states: the call holding `m` references to `y`, `n` to
`x` and one to each of `os`, the caller one more to each operand. -/
abbrev rs2 (l : List (Nat × Obj)) (P B : List (Nat × Nat)) (img : List (Nat × Obj))
    (raw : List (Nat × Nat)) (m n : Nat) (os : List Nat) : RunState :=
  rsH l P B img raw (heldB [(ya, m), (xa, n)] os) (heldB [(ya, m + 1), (xa, n + 1)] os)

/-- The states before the adoption: the pair's raw block the call's
token, nothing in flight. -/
def sN (m n : Nat) : RunState := rs2 l₀ [bP] B₀ l₁ [bP] m n []

abbrev s₀ : RunState := sN 0 0

theorem nd₀ : (l₀.map (·.1)).Nodup := by decide
theorem nd₁ : (l₁.map (·.1)).Nodup := by decide

theorem yObj_extent : yObj.extent = 3096 := by decide
theorem xObj_extent : xObj.extent = 6168 := by decide

/-- The bytes' heap checks, from the entry's with the pair appended. -/
theorem l₁_ok : HeapListOK A l₁ :=
  l₀_ok.snoc (o := pairXY) (by decide) (by decide) (by decide)
    (fun r hr => .inr (by
      simp only [pairXY, ObjBody.refs] at hr
      have h := (List.mem_filter.1 hr).1
      rcases List.mem_cons.1 h with rfl | h
      · decide
      · rw [List.mem_singleton.1 h]; decide))
    (fun q hq _ => by
      simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> decide)

/-- **The entry's view is consistent with its bytes.** -/
theorem wf₀ : V₀.WF A rd₀ := by
  have hlk : ∀ {a o}, (V₀.heap a = some o) → (a = ya ∧ o = yObj) ∨ (a = xa ∧ o = xObj) :=
    fun {a o} h => by
      have := (lookup_eq_some_iff nd₀).1 h
      simp only [l₀, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at this
      exact this
  refine ⟨(encodes_ofList_iff nd₀ _).mpr ⟨fun p hp => ?_, l₀_ok.2.1, l₀_ok.2.2⟩, by decide,
    fun b hb => ?_, by decide, fun b hb => ?_, l₁_ok.readerOf_within⟩
  · obtain ⟨hok, hwf, hen⟩ := l₀_ok.1 p hp
    have hp₁ : p ∈ l₁ := by
      simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [l₁]
    exact .of_encode hok hwf hen
      (readerOf_bytesAt nd₁ (fun q hq => (l₁_ok.1 q hq).2.1) l₁_ok.2.2 hp₁)
  · simp only [V₀, List.mem_singleton] at hb
    subst hb
    refine ⟨by decide, by decide, fun a o h => ?_, fun c hc hne => by simp_all [V₀]⟩
    rcases hlk h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [yObj_extent]; decide
    · rw [xObj_extent]; decide
  · simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨⟨yObj, rfl, Nat.le_refl _⟩, fun c oc hc hne => ?_, fun q hq => ?_, by decide⟩
      · rcases hlk hc with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · rw [xObj_extent]; decide
      · simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp only [yObj_extent] <;> decide
    · refine ⟨⟨xObj, rfl, Nat.le_refl _⟩, fun c oc hc hne => ?_, fun q hq => ?_, by decide⟩
      · rcases hlk hc with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
        · rw [yObj_extent]; decide
        · exact absurd rfl hne
      · simp only [V₀, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp only [xObj_extent] <;> decide

theorem isNat_y : IsNat s₀.g.V.heap ya yV := by
  unfold IsNat
  simp only [not_small_y, ↓reduceIte]
  rw [y_bytes]
  exact ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by rw [leBytes_length]; decide⟩

theorem isNat_x : IsNat s₀.g.V.heap xa xV := by
  unfold IsNat
  simp only [not_small_x, ↓reduceIte]
  rw [x_bytes]
  exact ⟨⟨by decide, _, _, rfl, rfl, rfl⟩, by rw [leBytes_length]; decide⟩

/-- **The entry**: the operands `2 ^ 49151` and `2 ^ 24575`, nothing of the
call's in flight. -/
theorem entry₀ : GcdEntry 0 gN s₀ :=
  ⟨by simp [ClosedEntry, GState.releasers, sN, rsH, gsH], by simp [sN, rsH, gsH], isNat_x, isNat_y⟩

/-! ## The discipline at the entry -/

theorem held_le (q : Nat) : s₀.mine q + hf q ≤ s₀.g.held q := by
  show heldOf ([(ya, 0), (xa, 0)] ++ []) q + heldOf [(ya, 1), (xa, 1)] q ≤
    heldOf ([(ya, 1), (xa, 1)] ++ []) q
  simp only [List.append_nil]
  by_cases h : q = ya
  · subst h; decide
  · by_cases h' : q = xa
    · subst h'; decide
    · simp [heldOf, List.lookup, beq_false_of_ne h, beq_false_of_ne h']

theorem tl : s₀.ThreadLocal hf := RunState.threadLocal_of_ofList l₀

/-- **The discipline at the entry**: both operands persistent, reached by
the caller's references; the pair's raw block the call's token. -/
theorem disc₀ : Discipline Q hf s₀ where
  inv := show GlobalInv V₀ (heldOf [(ya, 1), (xa, 1)]) [] [] from
    ⟨globalCount_of_check (l := l₀) (hl := [(ya, 1), (xa, 1)]) (by decide +kernel),
      fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl held_le
  committed := RunState.committed_of_nil rfl held_le
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList l₀
  threadLocal := tl
  present a ha := by rcases ha with rfl | rfl <;> rfl
  notDeleting _ _ h := by cases h
  retained a o ha ho h := by
    rcases ha with rfl | rfl <;> cases ho <;> exact absurd h (by decide)
  owned a o ha ho hu := by
    rcases ha with rfl | rfl <;> cases ho <;> exact absurd hu (by decide)
  staleSource _ _ h := absurd h (by simp [sN, rsH, gsH])
  pendingEdge := .of_nil (by simp [sN, rsH, gsH]) fun _ _ => by simp [sN, rsH, gsH]
  deletions := .empty rfl rfl
  tokens := ⟨fun _ _ h => h, fun b h => by
    rcases h with h | h
    · exact List.mem_append_left _ h
    · exact h.elim⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

theorem disc : DisciplineS Q (fun _ => False) hf [] s₀ := DisciplineS.iff_nil.mpr disc₀

/-! ## The trace's states, through the division

Steps 1–3: the operands' retains (`x` then `y`) and the state `[x, y]`
adopted at `pa`; 4–5: the state retired and its block freed; 6–10: the
loop's and Newton's retains of the divisor, `recip`'s retain, its
truncation's drop and its drop after the child; 11–12: the finish's two
drops, in the branch's order. Every object here is an operand or the
pair, so the images are concrete. -/

abbrev lP : List (Nat × Obj) := (pa, pairXY) :: l₀

theorem pairXY_extent : pairXY.extent = 24 := by decide
theorem pairXY_refs : pairXY.2.refs = [xa, ya] := by decide

def S3 : RunState := rs2 lP [] (bP :: B₀) l₁ [] 0 0 [pa]
/-- The state retired: its fields the division's `X` and `Y`. -/
def S4 : RunState := rs2 l₀ [bP] B₀ l₁ [bP] 1 1 []
/-- Its block freed. -/
def S5 : RunState := rs2 l₀ [] B₀ l₀ [] 1 1 []
/-- The call holding `m` references to `y` and `n` to `x`, nothing else. -/
def Sd (m n : Nat) : RunState := rs2 l₀ [] B₀ l₀ [] m n []

/-- The finish's states after its first drop. -/
def S11 : GcdFin → RunState
  | .up => Sd 2 0
  | _ => Sd 1 1

/-! ## The cursors through the division -/

def cz (f : GcdFin) (k : Nat) : GcdCursor := GcdCursor.start ((word f).drop k)

def c0 (f : GcdFin) : GcdCursor := cz f 0
def c1 (f : GcdFin) : GcdCursor := { cz f 1 with ra := some xa }
def c2 (f : GcdFin) : GcdCursor := { cz f 2 with ra := some xa, rb := some ya }
def c3 (f : GcdFin) : GcdCursor := { cz f 3 with st := some (.live pa xa ya) }
def c4 (f : GcdFin) : GcdCursor :=
  { cz f 4 with st := some (.retired pa 24), x := some xa, y := some ya, vals := some (xV, yV) }
/-- From the state's free through `recip`: the division's `X` and `Y`. -/
def cd (f : GcdFin) (k : Nat) : GcdCursor :=
  { cz f k with x := some xa, y := some ya, vals := some (xV, yV) }
/-- After the dividend's drop: `Y` alone. -/
def cy (f : GcdFin) (k : Nat) : GcdCursor := { cz f k with y := some ya, vals := some (xV, yV) }

/-- The cursor after the finish's first drop. -/
def c11 : GcdFin → GcdCursor
  | .up => cy .up 11
  | f => cd f 11

/-! ## The holdings -/

theorem hY_inc (m n : Nat) (os : List Nat) :
    heldB [(ya, m + 1), (xa, n)] os = fun q => heldB [(ya, m), (xa, n)] os q + single ya q - 0 :=
  heldB_inc ya m [(xa, n)] os

theorem hY_dec (m n : Nat) (os : List Nat) :
    heldB [(ya, m), (xa, n)] os = fun q => heldB [(ya, m + 1), (xa, n)] os q + 0 - single ya q :=
  heldB_dec ya m [(xa, n)] os

theorem hX_inc (m n : Nat) (os : List Nat) :
    heldB [(ya, m), (xa, n + 1)] os = fun q => heldB [(ya, m), (xa, n)] os q + single xa q - 0 := by
  rw [heldB_swap (by decide), heldB_swap (a := ya) (by decide)]
  exact heldB_inc xa n [(ya, m)] os

theorem hX_dec (m n : Nat) (os : List Nat) :
    heldB [(ya, m), (xa, n)] os = fun q => heldB [(ya, m), (xa, n + 1)] os q + 0 - single xa q := by
  rw [heldB_swap (by decide), heldB_swap (a := ya) (by decide)]
  exact heldB_dec xa n [(ya, m)] os

theorem heldB_y {m n : Nat} {os : List Nat} : heldB [(ya, m), (xa, n)] os ya = m := heldB_head

theorem heldB_x {m n : Nat} {os : List Nat} : heldB [(ya, m), (xa, n)] os xa = n := by
  rw [heldB_swap (by decide)]; exact heldB_head

/-! ## The count words and the invariant -/

theorem rcY : BytesAt (readerOf l₁) ya (rcBytes 0) := rcBytes_img (o := yObj) nd₁ l₁_ok (by simp [l₁]) rfl
theorem rcX : BytesAt (readerOf l₁) xa (rcBytes 0) := rcBytes_img (o := xObj) nd₁ l₁_ok (by simp [l₁]) rfl
theorem rcY₀ : BytesAt (readerOf l₀) ya (rcBytes 0) := rcBytes_img (o := yObj) nd₀ l₀_ok (by simp [l₀]) rfl
theorem rcX₀ : BytesAt (readerOf l₀) xa (rcBytes 0) := rcBytes_img (o := xObj) nd₀ l₀_ok (by simp [l₀]) rfl

theorem lookY {l : List (Nat × Obj)} (h : l = l₀ ∨ l = lP) : LeanHeap.ofList l ya = some yObj := by
  rcases h with rfl | rfl <;> rfl
theorem lookX {l : List (Nat × Obj)} (h : l = l₀ ∨ l = lP) : LeanHeap.ofList l xa = some xObj := by
  rcases h with rfl | rfl <;> rfl

/-- The operands alone pass the global count's check at any holdings:
both are persistent, so no count is asked, and neither has a field. -/
theorem check_ops (a b : Nat) : Check l₀ [(ya, a), (xa, b)] [] [] := by
  have hrefs : l₀.flatMap (fun p => p.2.2.refs) = [] := rfl
  unfold Check
  refine ⟨nd₀, List.nodup_nil, fun p hp _ => ?_, fun _ h => absurd h List.not_mem_nil,
    fun x hx => ?_, fun q hq _ => ?_, fun _ h => absurd h List.not_mem_nil⟩
  · simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · rw [hrefs] at hx; simp at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl

/-- The invariant of a state over the operands alone. -/
theorem inv_d {P raw : List (Nat × Nat)} {img : List (Nat × Obj)} (m n : Nat) :
    (gsH l₀ P B₀ img raw (heldB [(ya, m + 1), (xa, n + 1)] [])).Inv :=
  ⟨globalCount_of_check (check_ops (m + 1) (n + 1)), fun _ h => by cases h⟩

/-- Both operands persistent: the protected objects are left vacuously. -/
theorem stQ_ops {l l' : List (Nat × Obj)} (hl : l = l₀ ∨ l = lP) :
    ∀ x o, Q x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x :=
  stQ_zero fun x o hx ho => by
    rcases hx with rfl | rfl
    · rw [lookY hl] at ho; cases ho; rfl
    · rw [lookX hl] at ho; cases ho; rfl

/-- The call reaches each operand through the caller's reference. -/
theorem acc_op {l : List (Nat × Obj)} {P B raw : List (Nat × Nat)} {img : List (Nat × Obj)}
    {m n : Nat} {os : List Nat} {a : Nat} (ha : a = ya ∨ a = xa) :
    CallAccessible hf (rs2 l P B img raw m n os) a :=
  .root (.inl (Nat.lt_of_lt_of_le (by rcases ha with rfl | rfl <;> decide) (Nat.le_add_left _ _)))

/-- A primitive on one operand alone changes no heap entry and produces
only that operand. -/
theorem access_op {l : List (Nat × Obj)} {P B raw : List (Nat × Nat)} {img : List (Nat × Obj)}
    {m n : Nat} {os : List Nat} {a : Nat} {p : Nat → Nat} (ha : a = ya ∨ a = xa)
    (hp : ∀ x, x ≠ a → p x = 0) :
    ∀ x, (LeanHeap.ofList l x ≠ LeanHeap.ofList l x ∨ 0 < p x) →
      LeanHeap.ofList l x = none ∨ CallAccessible hf (rs2 l P B img raw m n os) x := by
  intro x hx
  rcases hx with hx | hx
  · exact absurd rfl hx
  · by_cases e : x = a
    · subst e; exact .inr (acc_op ha)
    · rw [hp x e] at hx; exact absurd hx (Nat.lt_irrefl 0)

/-- The heap's count at a persistent operand set to 0 is itself. -/
theorem setRc_op {l : List (Nat × Obj)} {a : Nat} {o : Obj} (hT : LeanHeap.ofList l a = some o)
    (hrc : o.1.rc = 0) : (LeanHeap.ofList l).setRc a 0 = LeanHeap.ofList l := by
  funext c
  by_cases h : c = a
  · subst h
    simp only [LeanHeap.setRc, ↓reduceIte]
    rw [hT]
    obtain ⟨⟨rc, cs, other, tag⟩, body⟩ := o
    simp only at hrc
    subst hrc
    rfl
  · simp [LeanHeap.setRc, h]

/-! ## Retains and drops of the operands in the division (6–12) -/

theorem incY (m n : Nat) : IncRefN ya 1 (Sd m n).g.V (Sd m n).g.rd (.ok ((Sd (m + 1) n).g.V, (Sd (m + 1) n).g.rd)) := by
  show RcUpdate (fun rc => incRefN rc 1) ya _ _ _ _
  exact rcUpdate0 (lookY (.inl rfl)) rfl rcY₀ (by decide)

theorem envIncY (m n : Nat) : EnvPrimX A (fun _ => 0) (single ya) (Sd m n).g (Sd (m + 1) n).g :=
  inc_env0 (lookY (.inl rfl)) rfl (by decide) (by rw [yObj_extent]; decide) rcY₀
    (hY_inc (m + 1) (n + 1) []) (inv_d (m + 1) n)

theorem envDecY (m n : Nat) : EnvPrimX A (single ya) (fun _ => 0) (Sd (m + 1) n).g (Sd m n).g :=
  dec_env0 (lookY (.inl rfl)) rfl (by decide) (by rw [yObj_extent]; decide) rcY₀
    (by show 1 ≤ heldB [(ya, m + 1 + 1), (xa, n + 1)] [] ya; rw [heldB_y]; omega)
    (hY_dec (m + 1) (n + 1) []) (inv_d m n)

theorem envDecX (m n : Nat) : EnvPrimX A (single xa) (fun _ => 0) (Sd m (n + 1)).g (Sd m n).g :=
  dec_env0 (lookX (.inl rfl)) rfl (by decide) (by rw [xObj_extent]; decide) rcX₀
    (by show 1 ≤ heldB [(ya, m + 1), (xa, n + 1 + 1)] [] xa; rw [heldB_x]; omega)
    (hX_dec (m + 1) (n + 1) []) (inv_d m n)

theorem ownIncY (m n : Nat) (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single ya) (Sd m n) (Sd (m + 1) n) .idle :=
  own_primH W Ψ (envIncY m n) (fun _ => Nat.zero_le _) (hY_inc m n [])
    (access_op (.inl rfl) fun _ h => single_ne h) (stQ_ops (.inl rfl))

theorem ownDecY (m n : Nat) (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single ya) (fun _ => 0) (Sd (m + 1) n) (Sd m n) .idle :=
  own_primH W Ψ (envDecY m n) (fun q => by
      by_cases e : q = ya
      · subst e; rw [single_self, heldB_y]; omega
      · rw [single_ne e]; exact Nat.zero_le _)
    (hY_dec m n []) (access_op (.inl rfl) fun _ _ => rfl) (stQ_ops (.inl rfl))

theorem ownDecX (m n : Nat) (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single xa) (fun _ => 0) (Sd m (n + 1)) (Sd m n) .idle :=
  own_primH W Ψ (envDecX m n) (fun q => by
      by_cases e : q = xa
      · subst e; rw [single_self, heldB_x]; omega
      · rw [single_ne e]; exact Nat.zero_le _)
    (hX_dec m n []) (access_op (.inr rfl) fun _ _ => rfl) (stQ_ops (.inl rfl))

/-- **A retain of `y` from the cut `k` to `k + 1` is `GcdStep`'s
`inc divY skip`** (the transitions ending at 6: the loop's, at 7:
Newton's, at 8: `recip`'s). -/
theorem stepIncY (f : GcdFin) (k m : Nat) (hk : k = 5 ∨ k = 6 ∨ k = 7) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (single ya) (Sd m 1) (Sd (m + 1) 1) .idle
      (cd f k) (cd f (k + 1)) := by
  rcases hk with rfl | rfl | rfl <;> cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .divY .skip, _, rfl, rfl, rfl, ya, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envIncY m 1, ⟨yObj, rfl, .inl rfl⟩, incY m 1⟩, rfl⟩⟩

/-- **A drop of `y` in `recip` is `GcdStep`'s `dec divY whole`** (9: the
truncation's, 10: after the child). -/
theorem stepDecY (f : GcdFin) (k m : Nat) (hk : k = 8 ∨ k = 9) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single ya) (fun _ => 0) (Sd (m + 1) 1) (Sd m 1) .idle
      (cd f k) (cd f (k + 1)) := by
  rcases hk with rfl | rfl <;> cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divY .whole, _, rfl, rfl, rfl, ya, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envDecY m 1, yObj, 0, rfl, rfl, .inr rfl,
      (setRc_op (lookY (.inl rfl)) rfl).symm⟩, rfl⟩⟩

/-- **The finish's first drop** (11): `y`'s at `.down`, `x`'s at `.up`. -/
theorem step11 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single (if f = .up then xa else ya)) (fun _ => 0) (Sd 2 1) (S11 f)
      .idle (cd f 10) (c11 f) := by
  rcases hf' with rfl | rfl
  · exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divY .whole, _, rfl, rfl, rfl, ya, rfl,
      ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envDecY 1 1, yObj, 0, rfl, rfl, .inr rfl,
        (setRc_op (lookY (.inl rfl)) rfl).symm⟩, rfl⟩⟩
  · exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divX .whole, _, rfl, rfl, rfl, xa, rfl,
      ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envDecX 2 0, xObj, 0, rfl, rfl, .inr rfl,
        (setRc_op (lookX (.inl rfl)) rfl).symm⟩, rfl⟩⟩

/-- **The finish's second drop** (12): `x`'s at `.down`, `y`'s at `.up`;
both reach `Sd 1 0` with `Y` alone bound. -/
theorem step12 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single (if f = .up then ya else xa)) (fun _ => 0) (S11 f) (Sd 1 0)
      .idle (c11 f) (cy f 12) := by
  rcases hf' with rfl | rfl
  · exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divX .whole, _, rfl, rfl, rfl, xa, rfl,
      ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envDecX 1 0, xObj, 0, rfl, rfl, .inr rfl,
        (setRc_op (lookX (.inl rfl)) rfl).symm⟩, rfl⟩⟩
  · exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .dec .divY .whole, _, rfl, rfl, rfl, ya, rfl,
      ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envDecY 1 0, yObj, 0, rfl, rfl, .inr rfl,
        (setRc_op (lookY (.inl rfl)) rfl).symm⟩, rfl⟩⟩

/-! ## The prefix (1–3): the operands' retains, the state adopted -/

theorem envIncXs : EnvPrimX A (fun _ => 0) (single xa) (sN 0 0).g (sN 0 1).g :=
  inc_env0 (lookX (.inl rfl)) rfl (by decide) (by rw [xObj_extent]; decide) rcX
    (hX_inc 1 1 []) (inv_d 0 1)

theorem envIncYs : EnvPrimX A (fun _ => 0) (single ya) (sN 0 1).g (sN 1 1).g :=
  inc_env0 (lookY (.inl rfl)) rfl (by decide) (by rw [yObj_extent]; decide) rcY
    (hY_inc 1 2 []) (inv_d 1 1)

theorem incXs : IncRefN xa 1 (sN 0 0).g.V (sN 0 0).g.rd (.ok ((sN 0 1).g.V, (sN 0 1).g.rd)) := by
  show RcUpdate (fun rc => incRefN rc 1) xa _ _ _ _
  exact rcUpdate0 (lookX (.inl rfl)) rfl rcX (by decide)

theorem incYs : IncRefN ya 1 (sN 0 1).g.V (sN 0 1).g.rd (.ok ((sN 1 1).g.V, (sN 1 1).g.rd)) := by
  show RcUpdate (fun rc => incRefN rc 1) ya _ _ _ _
  exact rcUpdate0 (lookY (.inl rfl)) rfl rcY (by decide)

theorem own1 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single xa) (sN 0 0) (sN 0 1) .idle :=
  own_primH W Ψ envIncXs (fun _ => Nat.zero_le _) (hX_inc 0 0 [])
    (access_op (.inr rfl) fun _ h => single_ne h) (stQ_ops (.inl rfl))

theorem own2 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single ya) (sN 0 1) (sN 1 1) .idle :=
  own_primH W Ψ envIncYs (fun _ => Nat.zero_le _) (hY_inc 0 1 [])
    (access_op (.inl rfl) fun _ h => single_ne h) (stQ_ops (.inl rfl))

theorem step1 (f : GcdFin) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (single xa) (sN 0 0) (sN 0 1) .idle (c0 f) (c1 f) := by
  cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refA .skip, _, rfl, rfl, rfl, xa, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envIncXs, ⟨xObj, rfl, .inl rfl⟩, incXs⟩, rfl⟩⟩

theorem step2 (f : GcdFin) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (single ya) (sN 0 1) (sN 1 1) .idle (c1 f) (c2 f) := by
  cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .inc .refB .skip, _, rfl, rfl, rfl, ya, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, envIncYs, ⟨yObj, rfl, .inl rfl⟩, incYs⟩, rfl⟩⟩

/-- The pair's references, against the holdings `heldB [(y, m), (x, n)]`. -/
theorem refs_le {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (q : Nat) :
    pairXY.2.refs.count q ≤ heldB [(ya, m), (xa, n)] [] q := by
  rw [pairXY_refs]
  by_cases ey : q = ya
  · subst ey; rw [heldB_y, show [xa, ya].count ya = 1 by decide]; omega
  · by_cases ex : q = xa
    · subst ex; rw [heldB_x, show [xa, ya].count xa = 1 by decide]; omega
    · rw [List.count_eq_zero.2 (by simp [ey, ex])]; exact Nat.zero_le _

/-- Off the pair and its fields, an edge's holdings vanish. -/
theorem held_out3 {m n : Nat} {os : List Nat} {q : Nat}
    (hq : q ∉ [ya, xa, pa]) (hos : ∀ b ∈ os, b = pa) :
    heldB [(ya, m), (xa, n)] os q + single pa q - pairXY.2.refs.count q = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  rw [heldB_out (by simp [hq.1, hq.2.1]) (fun h => hq.2.2 (hos q h)), single_ne hq.2.2, pairXY_refs,
    List.count_eq_zero.2 (by simp [hq.1, hq.2.1])]

/-- The pair's bytes, written before its adoption, encode it. -/
theorem pair_objAt : ObjAt A (readerOf l₁) pa pairXY := objAt_img nd₁ l₁_ok (q := (pa, pairXY)) (by simp [l₁])

/-- **The allocator's adoption of `[x, y]` at `pa`** (`AllocStep.adopt`). -/
theorem step3_alloc : AllocStep A (fun q => pairXY.2.refs.count q) (single pa) (sN 1 1).g S3.g :=
  .adopt (by rw [pairXY_extent]; exact List.mem_singleton_self _)
    (by rw [pairXY_extent]; exact List.mem_singleton_self _) rfl (by decide) rfl
    (refs_le (by omega) (by omega))
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList]; rfl) rfl
    (heldB_ext [ya, xa, pa] (by decide) (fun q hq => held_out3 hq (fun _ h => by cases h))
      ⟨by decide, by decide⟩)
    rfl rfl rfl (by rw [pairXY_extent]; rfl) rfl trivial

theorem own3 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun q => pairXY.2.refs.count q) (single pa) (sN 1 1) S3 .idle :=
  own_allocH W Ψ step3_alloc (refs_le (by omega) (by omega))
    (heldB_ext [ya, xa, pa] (by decide) (fun q hq => held_out3 hq (fun _ h => by cases h))
      ⟨by decide, by decide⟩)
    (fun x o h0 h1 => by
      by_cases e : x = pa
      · subst e
        simp only [LeanHeap.ofList, List.lookup, beq_self_eq_true, Option.some.injEq] at h1
        subst h1
        exact ⟨pair_objAt, pad_pair⟩
      · rw [lookup_cons_ne e] at h1; rw [h1] at h0; cases h0)
    (stQ_ops (.inl rfl))

theorem step3 (f : GcdFin) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun q => pairXY.2.refs.count q) (single pa) (sN 1 1) S3 .idle
      (c2 f) (c3 f) := by
  cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .adoptState, _, rfl, rfl, rfl, rfl, rfl, rfl,
    rawKept_of (by decide), pa, xa, ya, hP, rfl, rfl, by decide,
    keepsBut_of [] (by decide) (fun _ h => by cases h), ⟨step3_alloc, rfl, rfl⟩, rfl, rfl⟩⟩

/-! ## 4–5. The state retired, its block freed -/

theorem gv_y {l : List (Nat × Obj)} (h : LeanHeap.ofList l ya = some yObj) :
    GcdVal (LeanHeap.ofList l) ya yV :=
  ⟨⟨by decide, hN 0, 3072, by rw [y_bytes]; exact h, rfl, rfl⟩, by rw [y_bytes, leBytes_length]; decide⟩

theorem gv_x {l : List (Nat × Obj)} (h : LeanHeap.ofList l xa = some xObj) :
    GcdVal (LeanHeap.ofList l) xa xV :=
  ⟨⟨by decide, hN 0, 6144, by rw [x_bytes]; exact h, rfl, rfl⟩, by rw [x_bytes, leBytes_length]; decide⟩

/-- The retirement's holdings: the pair's reference spent, its fields'
produced. -/
theorem held_ret {m n : Nat} :
    heldB [(ya, m + 1), (xa, n + 1)] [] =
      fun q => heldB [(ya, m), (xa, n)] [pa] q + pairXY.2.refs.count q - single pa q := by
  refine heldB_ext [ya, xa, pa] ?_ (fun q hq => ?_) ⟨fun b hb => ?_, fun _ h => by cases h⟩
  rotate_left 2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [heldB_y, heldB_y, pairXY_refs, single_ne (by decide),
        show [xa, ya].count ya = 1 by decide]; omega
    · rw [heldB_x, heldB_x, pairXY_refs, single_ne (by decide),
        show [xa, ya].count xa = 1 by decide]; omega
    · rw [heldB_os (by simp; decide) (by decide), heldB_out (by simp; decide) (by decide), pairXY_refs,
        single_self, show [xa, ya].count pa = 0 by decide]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [heldB_out (by simp [hq.1, hq.2.1]) (by simp [hq.2.2]), single_ne hq.2.2, pairXY_refs,
      List.count_eq_zero.2 (by simp [hq.1, hq.2.1])]

theorem step4_alloc : AllocStep A (single pa) (fun q => pairXY.2.refs.count q) S3.g S4.g :=
  .retire (p := pa) (o := pairXY) rfl rfl (by decide) (by decide) (StaleOnly.nil _)
    (fun _ h => by cases h)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _; rw [retire_ofList]; rfl) rfl
    held_ret rfl rfl rfl rfl rfl pair_objAt

theorem own4 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single pa) (fun q => pairXY.2.refs.count q) S3 S4 .idle :=
  own_allocH W Ψ step4_alloc
    (fun q => by
      by_cases e : q = pa
      · subst e; rw [single_self, heldB_os (by simp; decide) (by decide)]; exact Nat.le_refl _
      · rw [single_ne e]; exact Nat.zero_le _)
    held_ret
    (fun x o h0 h1 => by
      by_cases e : x = pa
      · subst e; simp [LeanHeap.ofList, l₀, List.lookup] at h1
      · rw [lookup_cons_ne e] at h0; rw [h0] at h1; cases h1)
    (stQ_ops (.inr rfl))

theorem step4 (f : GcdFin) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single pa) (fun q => pairXY.2.refs.count q) S3 S4 .idle
      (c3 f) (c4 f) := by
  cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .retireState, _, rfl, rfl, rfl,
    rfl, rfl, step4_alloc, rawKept_of (by decide), rfl, rfl, pa, xa, ya, pairXY, rfl, rfl, rfl, rfl,
    rfl, (by decide : (pa, pairXY.extent) ∈ [bP]),
    keepsBut_of [] (by decide) (fun _ h => by cases h),
    xV, yV, gv_x (lookX (.inr rfl)), gv_y (lookY (.inr rfl)), rfl⟩⟩

/-- The freed block's stale bytes dropped from the image: a write within
the block, so a later allocation may reuse it. -/
theorem w5 : WritesOnly (readerOf l₁) (readerOf l₀) pa 24 := fun x hx =>
  (LeanObjectModelTests.GcdWitness.readerOf_snoc l₀ pa pairXY (by decide) x (by rw [pairXY_extent]; exact hx)).symm

theorem step5_alloc : AllocStep A (fun _ => 0) (fun _ => 0) S4.g S5.g :=
  .free (p := pa) (n := 24) (.inl (by decide)) (by decide) rfl w5 rfl rfl rfl rfl
    rfl rfl

theorem own5 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) S4 S5 .idle :=
  own_allocH W Ψ step5_alloc (fun _ => Nat.zero_le _) rfl
    (fun _ _ h0 h1 => nomatch h0.symm.trans h1) (stQ_ops (.inl rfl))

theorem step5 (f : GcdFin) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) S4 S5 .idle (c4 f) (cd f 5) := by
  cases f <;>
  exact ⟨by unfold GcdRoles; decide, .inl ⟨[], .freeState, _, rfl, rfl, rfl,
    rfl, rfl, step5_alloc, fun _ => rfl, fun _ => rfl, rfl,
    keepsBut_of [xa, ya] (by decide) (fun b hb =>
      keeps_ofH rfl rfl rfl rfl rfl fun o ho x _ hx => w5 x (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [lookX (.inl rfl)] at ho; cases ho; rw [xObj_extent] at hx
          have : xa = 4096 := rfl; have : pa = 12288 := rfl; omega
        · rw [lookY (.inl rfl)] at ho; cases ho; rw [yObj_extent] at hx
          have : ya = 64 := rfl; have : pa = 12288 := rfl; omega))),
    pa, 24, rfl, rawKept_of (by decide), rfl, rfl, rfl⟩⟩

/-! ## The scratch result: general capacities, a general placement

The division's quotient `2 ^ 24576` and remainder `0` are fresh
`ByteArray`s whose capacities `cq` and `cr` the runtime's buffers decide:
they depend on the estimate's size and on how many corrections the finish
took, so on `recip`'s value, and Lean's `ByteArray` has no capacity to
bound them. Their addresses, and the result pair's, are the allocator's.
The grammar derives neither, so the trace is stated for any capacities
and addresses meeting `Place`: the layout facts this model uses of a
successful run's allocations at the allocator's own addresses (sizes
within `mallocMax`, blocks valid in the profile and apart from the live
operands'). The trace does not replay the allocator: six private edges
at the cut before `bindRes` (three allocations, three adoptions) supply
the finished quotient, remainder and result pair, whose values the
grammar checks there. -/

/-- **A placement of the scratch result** (quotient `q` of capacity `cq`,
remainder `r` of capacity `cr`, result pair `s`): the quotient's bytes
within its capacity (`Obj.WF`'s scalar-array clause, `Heap.lean:210-212`),
each block within `mallocMax` and valid in the profile, the blocks apart
from each other and from the operands' (`y`'s at `0x40`, 3096 bytes,
and `x`'s at `0x1000`, 6168 bytes: this trace's, not a general run's). -/
structure Place (A : AddrProfile) (cq cr q r s : Nat) : Prop where
  cap : 3080 ≤ cq
  mq : 24 + cq ≤ mallocMax
  mr : 24 + cr ≤ mallocMax
  oq : ObjAddrOK A q (24 + cq)
  or : ObjAddrOK A r (24 + cr)
  os : ObjAddrOK A s 24
  qy : q + (24 + cq) ≤ ya ∨ ya + 3096 ≤ q
  qx : q + (24 + cq) ≤ xa ∨ xa + 6168 ≤ q
  ry : r + (24 + cr) ≤ ya ∨ ya + 3096 ≤ r
  rx : r + (24 + cr) ≤ xa ∨ xa + 6168 ≤ r
  sy : s + 24 ≤ ya ∨ ya + 3096 ≤ s
  sx : s + 24 ≤ xa ∨ xa + 6168 ≤ s
  qr : q + (24 + cq) ≤ r ∨ r + (24 + cr) ≤ q
  qs : q + (24 + cq) ≤ s ∨ s + 24 ≤ q
  rs : r + (24 + cr) ≤ s ∨ s + 24 ≤ r

/-! ### One admissible placement -/

/-- The fixed layout's remainder address, just past the quotient. -/
def rFix (cq : Nat) : Nat := 0x2818 + align8 (24 + cq)

/-- **The condition under which the fixed layout fits** (the result pair
at `8`, the quotient at `0x2818`, just past `x`, its range covering the
freed state pair's at `0x3000`, the remainder after it). Given
`3080 ≤ cq` and both sizes within `mallocMax`, over all layouts the
exact condition is `(cr ≤ 912 ∧ 0x2818 + 24 + cq ≤ A.top) ∨ 0x2818 +
min (align8 (24 + cq) + 24 + cr) (align8 (24 + cr) + 24 + cq) ≤ A.top`
(the remainder in the gap below `x` when small, else both past `x` in
either order); this layout misses only the first case and the order's
padding, at most 7 bytes. -/
def ScratchFits (A : AddrProfile) (cq cr : Nat) : Prop := rFix cq + (24 + cr) ≤ A.top

theorem align8_ge (n : Nat) : n ≤ align8 n := by unfold align8; omega
theorem align8_le (n : Nat) : align8 n ≤ n + 7 := by unfold align8; omega
theorem align8_mod (n : Nat) : align8 n % 8 = 0 := by unfold align8; omega

/-- **The fixed layout is a placement** whenever the quotient's capacity
is at least `3080`, it fits, and the sizes are within `mallocMax`
(`A.top ≤ 2 ^ 64` does not bound them). -/
theorem Place.exists {A : AddrProfile} {cq cr : Nat} (hcap : 3080 ≤ cq)
    (mq : 24 + cq ≤ mallocMax) (mr : 24 + cr ≤ mallocMax) (hfit : ScratchFits A cq cr) :
    Place A cq cr 0x2818 (rFix cq) 8 := by
  have h1 := align8_ge (24 + cq)
  have h2 := align8_mod (24 + cq)
  have e1 : ya = 64 := rfl
  have e2 : xa = 4096 := rfl
  unfold ScratchFits rFix at hfit
  refine ⟨hcap, mq, mr, ⟨by decide, by decide, by omega⟩, ⟨?_, ?_, hfit⟩, ⟨by decide, by decide, by omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold rFix) <;> omega

/-! ### The scratch objects -/

section Scratch

variable (cq cr q r : Nat)

/-- The quotient's bytes: `2 ^ 24576`, 385 limbs. -/
abbrev qV : Nat := 2 ^ 24576

theorem q_bytes : bigNatBytes qV = powBytes 385 24576 := by unfold qV; rw [bytes_pow]

def qN : Obj := (hN 1, .sarray cq (powBytes 385 24576))
def rN : Obj := (hN 1, .sarray cr [])
def resN : Obj := (hP, .ctor [q, r] [])

theorem qN_extent : (qN cq).extent = 24 + cq := by
  simp [qN, hN, Obj.extent, ObjHdr.elemSize, Layout.sarrayDataOff, Layout.linearMarkMask]
theorem rN_extent : (rN cr).extent = 24 + cr := by
  simp [rN, hN, Obj.extent, ObjHdr.elemSize, Layout.sarrayDataOff, Layout.linearMarkMask]
theorem resN_extent : (resN q r).extent = 24 := by
  simp [resN, hP, Obj.extent, align8, Layout.ctorObjsOff]

variable {cq cr q r}

theorem qN_wf (hq : 3080 ≤ cq) : (qN cq).WF := by
  have hl : (powBytes 385 24576).length = 3080 := leBytes_length _ _
  unfold Obj.WF qN hN
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [ObjBody.fields, ObjHdr.elemSize, Layout.linearMarkMask, hl]
  omega

theorem rN_wf : (rN cr).WF := by
  unfold Obj.WF rN hN
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [ObjBody.fields, ObjHdr.elemSize, Layout.linearMarkMask]

theorem resN_wf (hq : q < addrSpace) (hr : r < addrSpace) : (resN q r).WF := by
  unfold Obj.WF resN hP
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro w hw
    simp only [ObjBody.fields, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  · simp [align8, Layout.ctorObjsOff, Layout.maxCtorTag, Layout.maxCtorScalarsSize]

end Scratch

/-! ### Facts of a placement -/

section Placed

variable {cq cr q r s : Nat} (hp : Place A cq cr q r s)
include hp

theorem Place.ne : q ≠ ya ∧ q ≠ xa ∧ r ≠ ya ∧ r ≠ xa ∧ s ≠ ya ∧ s ≠ xa ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  have e1 : ya = 64 := rfl
  have e2 : xa = 4096 := rfl
  have := hp.qy; have := hp.qx; have := hp.ry; have := hp.rx; have := hp.sy; have := hp.sx
  have := hp.qr; have := hp.qs; have := hp.rs
  omega

theorem Place.lt : q < addrSpace ∧ r < addrSpace := by
  have h1 := hp.oq.2.2; have h2 := hp.or.2.2
  have h3 : A.top ≤ 2 ^ 48 := by decide
  have h4 : (2 : Nat) ^ 48 ≤ addrSpace := by decide
  omega

/-! The images: the operands, then the quotient, the remainder and the
result pair as their blocks are allocated (`readerOf_snoc`). -/

def imgQ : List (Nat × Obj) := l₀ ++ [(q, qN cq)]
def imgQR : List (Nat × Obj) := imgQ (cq := cq) (q := q) ++ [(r, rN cr)]
def img0 : List (Nat × Obj) := imgQR (cq := cq) (cr := cr) (q := q) (r := r) ++ [(s, resN q r)]

omit hp in
theorem mem_l₀ {x : Nat × Obj} (h : x ∈ l₀) : x = (ya, yObj) ∨ x = (xa, xObj) := by
  simpa [l₀] using h

theorem imgQ_ok : HeapListOK A (imgQ (cq := cq) (q := q)) :=
  l₀_ok.snoc (by rw [qN_extent]; exact hp.oq) (qN_wf hp.cap) trivial (fun _ h => by cases h)
    (fun x hx _ => by
      rcases mem_l₀ hx with rfl | rfl
      · rw [qN_extent, yObj_extent]; exact hp.qy.symm
      · rw [qN_extent, xObj_extent]; exact hp.qx.symm)

theorem imgQR_ok : HeapListOK A (imgQR (cq := cq) (cr := cr) (q := q) (r := r)) :=
  (imgQ_ok hp).snoc (by rw [rN_extent]; exact hp.or) rN_wf trivial (fun _ h => by cases h)
    (fun x hx _ => by
      rcases List.mem_append.1 hx with hx | hx
      · rcases mem_l₀ hx with rfl | rfl
        · rw [rN_extent, yObj_extent]; exact hp.ry.symm
        · rw [rN_extent, xObj_extent]; exact hp.rx.symm
      · obtain rfl := List.mem_singleton.1 hx
        rw [rN_extent, qN_extent]; exact hp.qr)

theorem img0_ok : HeapListOK A (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) := by
  obtain ⟨-, -, -, -, -, -, hqr, hqs, hrs⟩ := hp.ne
  refine (imgQR_ok hp).snoc (by rw [resN_extent]; exact hp.os) (resN_wf hp.lt.1 hp.lt.2) trivial
    (fun w hw => .inr ?_) (fun x hx _ => ?_)
  · have hw' : w ∈ [q, r] := by
      rw [resN, ObjBody.refs_eq_filter] at hw; exact (List.mem_filter.1 hw).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;>
      rw [imgQR, imgQ, List.lookup_append, List.lookup_append, Option.isSome_or, Option.isSome_or] <;> simp [List.lookup]
  · rw [resN_extent]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases mem_l₀ hx with rfl | rfl
        · rw [yObj_extent]; exact hp.sy.symm
        · rw [xObj_extent]; exact hp.sx.symm
      · obtain rfl := List.mem_singleton.1 hx
        rw [qN_extent]; exact hp.qs
    · obtain rfl := List.mem_singleton.1 hx
      rw [rN_extent]; exact hp.rs

end Placed

/-! ### 13–18. The scratch result: three allocations and three adoptions (private) -/

theorem erase_ne {a b : Nat × Nat} {l : List (Nat × Nat)} (h : a ≠ b) :
    (a :: l).erase b = a :: l.erase b := by
  simp [beq_iff_eq, h]

theorem erase_self {a : Nat × Nat} {l : List (Nat × Nat)} : (a :: l).erase a = l := by
  simp

/-- A shadowed entry of `heldB`'s list: one more reference to `p`. -/
theorem heldOf_skip {base L : List (Nat × Nat)} {p z v : Nat} (h : z ≠ p) :
    heldOf (base ++ (p, v) :: L) z = heldOf (base ++ L) z := by
  induction base with
  | nil => exact heldOf_cons_ne h
  | cons b bs ih =>
    obtain ⟨a, w⟩ := b
    by_cases e : z = a
    · subst e; simp only [List.cons_append]; rw [heldOf_cons_self, heldOf_cons_self]
    · simp only [List.cons_append]; rw [heldOf_cons_ne e, heldOf_cons_ne e]; exact ih

/-- The holdings after an adoption of an object without references:
one more to it. -/
theorem held_adopt {m n p : Nat} {os : List Nat} {o : Obj} (h1 : p ≠ ya) (h2 : p ≠ xa)
    (hos : p ∉ os) (ho : o.2.refs = []) :
    heldB [(ya, m), (xa, n)] (p :: os) = fun z => heldB [(ya, m), (xa, n)] os z + single p z - o.2.refs.count z := by
  funext z
  rw [ho, List.count_nil, Nat.sub_zero]
  by_cases e : z = p
  · subst e
    rw [heldB_os (by simp [h1, h2]) List.mem_cons_self, heldB_out (by simp [h1, h2]) hos, single_self]
  · rw [single_ne e, Nat.add_zero]
    unfold heldB
    rw [List.map_cons, heldOf_skip e]

theorem held_pair {m n q r s : Nat} (hq : q ≠ ya ∧ q ≠ xa) (hr : r ≠ ya ∧ r ≠ xa)
    (hs : s ≠ ya ∧ s ≠ xa) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hrefs : (resN q r).2.refs = [q, r]) :
    heldB [(ya, m), (xa, n)] [s] =
      fun z => heldB [(ya, m), (xa, n)] [r, q] z + single s z - (resN q r).2.refs.count z := by
  funext z
  rw [hrefs]
  have hbs : ∀ w, w ≠ ya → w ≠ xa → w ∉ [(ya, m), (xa, n)].map (·.1) := fun w h1 h2 => by simp [h1, h2]
  by_cases e1 : z = s
  · subst e1
    rw [heldB_os (hbs _ hs.1 hs.2) (by simp), heldB_out (hbs _ hs.1 hs.2) (by simp [Ne.symm hqs, Ne.symm hrs]),
      single_self, List.count_eq_zero.2 (by simp [Ne.symm hqs, Ne.symm hrs])]
  · rw [single_ne e1]
    by_cases e2 : z = q
    · subst e2
      rw [heldB_out (hbs _ hq.1 hq.2) (by simp [hqs]), heldB_os (hbs _ hq.1 hq.2) (by simp),
        show [z, r].count z = 1 by simp [Ne.symm hqr]]
    · by_cases e3 : z = r
      · subst e3
        rw [heldB_out (hbs _ hr.1 hr.2) (by simp [hrs]), heldB_os (hbs _ hr.1 hr.2) (by simp),
          show [q, z].count z = 1 by simp [hqr]]
      · rw [List.count_eq_zero.2 (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e2, e3⟩)]
        simp only [Nat.add_zero, Nat.sub_zero]
        unfold heldB
        simp only [List.map_cons, List.map_nil]
        rw [heldOf_skip e1, heldOf_skip e3, heldOf_skip e2]

/-- The protected objects, both operands persistent, left vacuously from
any heap holding them. -/
theorem stQ_of {l l' : List (Nat × Obj)} (hy : LeanHeap.ofList l ya = some yObj)
    (hx : LeanHeap.ofList l xa = some xObj) :
    ∀ x o, Q x → LeanHeap.ofList l x = some o → 0 < o.1.rc →
      LeanHeap.ofList l' x = LeanHeap.ofList l x :=
  stQ_zero fun x o hx' ho => by
    rcases hx' with rfl | rfl
    · rw [hy] at ho; cases ho; rfl
    · rw [hx] at ho; cases ho; rfl

/-- The cut before `bindRes`: neither a landing nor a release's. -/
theorem notLand12 (f : GcdFin) (hf' : f = .down ∨ f = .up) :
    ∀ r rest, (cy f 12).rest ≠ .inc r .land :: rest ∧ (cy f 12).rest ≠ .dec r .relLand :: rest := by
  rcases hf' with rfl | rfl <;>
  exact fun _ _ => ⟨fun h => (nomatch congrArg List.head? h), fun h => (nomatch congrArg List.head? h)⟩

theorem roles12 (f : GcdFin) (hf' : f = .down ∨ f = .up) : GcdRoles gN (cy f 12) := by
  rcases hf' with rfl | rfl <;> (unfold GcdRoles; decide)

theorem raw12 (f : GcdFin) (hf' : f = .down ∨ f = .up) {s s' : RunState} :
    GcdRawKept (cy f 12) [] s s' := by
  rcases hf' with rfl | rfl <;> exact rawKept_of (by decide)

theorem heap12 (f : GcdFin) (hf' : f = .down ∨ f = .up) :
    ∀ b ∈ gN.heapOps ++ (cy f 12).liveAddrs, b ∈ [xa, ya] := by
  rcases hf' with rfl | rfl <;> decide

section Placed2

variable {cq cr q r s : Nat} (hp : Place A cq cr q r s)

abbrev bq (cq q : Nat) : Nat × Nat := (q, 24 + cq)
abbrev br (cr r : Nat) : Nat × Nat := (r, 24 + cr)
abbrev bs (s : Nat) : Nat × Nat := (s, 24)

def T13 (cq q : Nat) : RunState := rs2 l₀ [bq cq q] B₀ (imgQ (cq := cq) (q := q)) [bq cq q] 1 0 []
def T14 (cq cr q r : Nat) : RunState :=
  rs2 l₀ [br cr r, bq cq q] B₀ (imgQR (cq := cq) (cr := cr) (q := q) (r := r)) [br cr r, bq cq q] 1 0 []
def T15 (cq cr q r s : Nat) : RunState :=
  rs2 l₀ [bs s, br cr r, bq cq q] B₀ (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))
    [bs s, br cr r, bq cq q] 1 0 []
def T16 (cq cr q r s : Nat) : RunState :=
  rs2 ((q, qN cq) :: l₀) [bs s, br cr r] (bq cq q :: B₀)
    (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) [bs s, br cr r] 1 0 [q]
def T17 (cq cr q r s : Nat) : RunState :=
  rs2 ((r, rN cr) :: (q, qN cq) :: l₀) [bs s] (br cr r :: bq cq q :: B₀)
    (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) [bs s] 1 0 [r, q]
def T18 (cq cr q r s : Nat) : RunState :=
  rs2 ((s, resN q r) :: (r, rN cr) :: (q, qN cq) :: l₀) [] (bs s :: br cr r :: bq cq q :: B₀)
    (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) [] 1 0 [s]

include hp

theorem w13 : WritesOnly (readerOf l₀) (readerOf (imgQ (cq := cq) (q := q))) q (24 + cq) :=
  qN_extent cq ▸ LeanObjectModelTests.GcdWitness.readerOf_snoc l₀ q (qN cq) (qN_wf hp.cap)
omit hp in
theorem w14 : WritesOnly (readerOf (imgQ (cq := cq) (q := q)))
    (readerOf (imgQR (cq := cq) (cr := cr) (q := q) (r := r))) r (24 + cr) :=
  rN_extent cr ▸ LeanObjectModelTests.GcdWitness.readerOf_snoc _ r (rN cr) rN_wf
theorem w15 : WritesOnly (readerOf (imgQR (cq := cq) (cr := cr) (q := q) (r := r)))
    (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) s 24 :=
  resN_extent q r ▸ LeanObjectModelTests.GcdWitness.readerOf_snoc _ s (resN q r) (resN_wf hp.lt.1 hp.lt.2)

omit hp in
theorem pack {p n : Nat} (h : ObjAddrOK A p n) (hn : 0 < n) : Packable p :=
  AddrProfile.packable_of_le (by decide) hn h.rangeOK

omit hp in
/-- The operands' objects and blocks apart from a block apart from both. -/
theorem apart_ops {p n : Nat} {P : List (Nat × Nat)} (hy : p + n ≤ ya ∨ ya + 3096 ≤ p)
    (hx : p + n ≤ xa ∨ xa + 6168 ≤ p) (hP : ∀ b ∈ P, p + n ≤ b.1 ∨ b.1 + b.2 ≤ p) :
    (AllocView.mk (.ofList l₀) P B₀).Apart p n :=
  apart_of (fun x hx' => by
      rcases mem_l₀ hx' with rfl | rfl
      · rw [yObj_extent]; exact hy
      · rw [xObj_extent]; exact hx)
    hP (fun b hb => by
      simp only [B₀, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [yObj_extent]; exact hy
      · rw [xObj_extent]; exact hx)

theorem step13_alloc : AllocStep A (fun _ => 0) (fun _ => 0) (Sd 1 0).g (T13 cq q).g :=
  .alloc (p := q) (n := 24 + cq) (by omega) hp.oq (apart_ops hp.qy hp.qx (fun _ h => by cases h))
    rfl (w13 hp) rfl rfl rfl rfl rfl rfl (pack hp.oq (by omega)) hp.mq

theorem step14_alloc : AllocStep A (fun _ => 0) (fun _ => 0) (T13 cq q).g (T14 cq cr q r).g :=
  .alloc (p := r) (n := 24 + cr) (by omega) hp.or
    (apart_ops hp.ry hp.rx (fun b hb => by
      obtain rfl := List.mem_singleton.1 hb; exact hp.qr.symm))
    rfl w14 rfl rfl rfl rfl rfl rfl (pack hp.or (by omega)) hp.mr

theorem step15_alloc : AllocStep A (fun _ => 0) (fun _ => 0) (T14 cq cr q r).g (T15 cq cr q r s).g :=
  .alloc (p := s) (n := 24) (by omega) hp.os
    (apart_ops hp.sy hp.sx (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hp.rs.symm
      · exact hp.qs.symm))
    rfl (w15 hp) rfl rfl rfl rfl rfl rfl (pack hp.os (by omega)) (by decide)


omit hp in
theorem pne {a b c d : Nat} (h : a ≠ c) : (a, b) ≠ (c, d) := fun e => h (Prod.mk.inj e).1

omit hp in
theorem none_l₀ {p : Nat} (h1 : p ≠ ya) (h2 : p ≠ xa) : LeanHeap.ofList l₀ p = none := by
  simp [LeanHeap.ofList, l₀, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2]

omit hp in
theorem qN_refs : (qN cq).2.refs = [] := rfl
omit hp in
theorem rN_refs : (rN cr).2.refs = [] := rfl

theorem resN_refs : (resN q r).2.refs = [q, r] := by
  have h1 := hp.oq.2.1; have h2 := hp.or.2.1
  have a1 : ¬ q % 2 = 1 := by omega
  have a2 : ¬ r % 2 = 1 := by omega
  rw [resN, ObjBody.refs_eq_filter]
  simp [ObjBody.fields, ObjBody.refWord, IsScalar, a1, a2]

theorem img0_nd : ((img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)).map (·.1)).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have e1 : ya = 64 := rfl
  have e2 : xa = 4096 := rfl
  simp only [img0, imgQR, imgQ, l₀, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, not_false⟩ <;> omega

theorem objAt0 {x : Nat × Obj} (hx : x ∈ img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) :
    ObjAt A (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) x.1 x.2 :=
  objAt_img (img0_nd hp) (img0_ok hp) hx

theorem step16_alloc :
    AllocStep A (fun z => (qN cq).2.refs.count z) (single q) (T15 cq cr q r s).g (T16 cq cr q r s).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hpend : [bs s, br cr r, bq cq q].erase (q, (qN cq).extent) = [bs s, br cr r] := by
    rw [qN_extent, erase_ne (pne (Ne.symm h8)), erase_ne (pne (Ne.symm h7)), erase_self]
  exact .adopt (p := q) (o := qN cq) (by rw [qN_extent]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by rw [qN_extent]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (none_l₀ h1 h2) (qN_wf hp.cap) rfl (fun _ => by rw [qN_refs]; exact Nat.zero_le _)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList, hpend, qN_extent])
    rfl (held_adopt h1 h2 List.not_mem_nil qN_refs) rfl rfl rfl hpend.symm rfl rfl

theorem step17_alloc :
    AllocStep A (fun z => (rN cr).2.refs.count z) (single r) (T16 cq cr q r s).g (T17 cq cr q r s).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hpend : [bs s, br cr r].erase (r, (rN cr).extent) = [bs s] := by
    rw [rN_extent, erase_ne (pne (Ne.symm h9)), erase_self]
  exact .adopt (p := r) (o := rN cr) (by rw [rN_extent]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [rN_extent]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by show LeanHeap.ofList ((q, qN cq) :: l₀) r = none
        rw [lookup_cons_ne (Ne.symm h7)]; exact none_l₀ h3 h4) rN_wf rfl
    (fun _ => by rw [rN_refs]; exact Nat.zero_le _)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList, hpend, rN_extent])
    rfl (held_adopt h3 h4 (by simp [Ne.symm h7]) rN_refs) rfl rfl rfl hpend.symm rfl rfl

theorem step18_alloc :
    AllocStep A (fun z => (resN q r).2.refs.count z) (single s) (T17 cq cr q r s).g (T18 cq cr q r s).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hpend : [bs s].erase (s, (resN q r).extent) = [] := by rw [resN_extent, erase_self]
  exact .adopt (p := s) (o := resN q r) (by rw [resN_extent]; exact List.mem_cons_self)
    (by rw [resN_extent]; exact List.mem_cons_self)
    (by show LeanHeap.ofList ((r, rN cr) :: (q, qN cq) :: l₀) s = none
        rw [lookup_cons_ne (Ne.symm h9), lookup_cons_ne (Ne.symm h8)]; exact none_l₀ h5 h6)
    (resN_wf hp.lt.1 hp.lt.2) rfl
    (fun z => by
      rw [resN_refs hp]
      change _ ≤ heldB [(ya, 1 + 1), (xa, 0 + 1)] [r, q] z
      by_cases e1 : z = q
      · subst e1
        rw [heldB_os (by simp [h1, h2]) (by simp), show [z, r].count z = 1 by simp [Ne.symm h7]]
        exact Nat.le_refl _
      · by_cases e2 : z = r
        · subst e2
          rw [heldB_os (by simp [h3, h4]) (by simp), show [q, z].count z = 1 by simp [h7]]
          exact Nat.le_refl _
        · rw [List.count_eq_zero.2 (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e1, e2⟩)]
          exact Nat.zero_le _)
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList, hpend, resN_extent])
    rfl (held_pair ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ h7 h8 h9 (resN_refs hp)) rfl rfl rfl hpend.symm rfl trivial

/-! The six private edges, at the cut before `bindRes`, as own edges and
as `GcdStep`s. -/

omit hp in
theorem hap_ops {p n : Nat} (hy : p + n ≤ ya ∨ ya + 3096 ≤ p) (hx : p + n ≤ xa ∨ xa + 6168 ≤ p) :
    ∀ b ∈ [xa, ya], ∀ o, LeanHeap.ofList l₀ b = some o → b + o.extent ≤ p ∨ p + n ≤ b := by
  intro b hb o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rw [lookX (.inl rfl)] at ho; cases ho; rw [xObj_extent]; exact hx.symm
  · rw [lookY (.inl rfl)] at ho; cases ho; rw [yObj_extent]; exact hy.symm

theorem own13 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (Sd 1 0) (T13 cq q) .idle :=
  own_allocH W Ψ (step13_alloc hp) (fun _ => Nat.zero_le _) rfl
    (fun _ _ h0 h1 => nomatch h0.symm.trans h1)
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))
theorem own14 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (T13 cq q) (T14 cq cr q r) .idle :=
  own_allocH W Ψ (step14_alloc hp) (fun _ => Nat.zero_le _) rfl
    (fun _ _ h0 h1 => nomatch h0.symm.trans h1)
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))
theorem own15 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (T14 cq cr q r) (T15 cq cr q r s) .idle :=
  own_allocH W Ψ (step15_alloc hp) (fun _ => Nat.zero_le _) rfl
    (fun _ _ h0 h1 => nomatch h0.symm.trans h1)
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))

theorem priv13 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (Sd 1 0) (T13 cq q) .idle (cy f 12) (cy f 12) :=
  priv_allocG W (roles12 f hf') (notLand12 f hf') (step13_alloc hp) (w13 hp) (raw12 f hf') [xa, ya]
    (heap12 f hf') (hap_ops hp.qy hp.qx)
theorem priv14 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (T13 cq q) (T14 cq cr q r) .idle
      (cy f 12) (cy f 12) :=
  priv_allocG W (roles12 f hf') (notLand12 f hf') (step14_alloc hp) w14 (raw12 f hf') [xa, ya]
    (heap12 f hf') (hap_ops hp.ry hp.rx)
theorem priv15 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (T14 cq cr q r) (T15 cq cr q r s) .idle
      (cy f 12) (cy f 12) :=
  priv_allocG W (roles12 f hf') (notLand12 f hf') (step15_alloc hp) (w15 hp) (raw12 f hf') [xa, ya]
    (heap12 f hf') (hap_ops hp.sy hp.sx)

omit hp in
/-- A new object of an adoption is encoded and padded where it stands. -/
theorem reads_new {l : List (Nat × Obj)} {p : Nat} {o : Obj}
    (hobj : ObjAt A (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) p o)
    (hpad : ZeroPadded (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) p o) :
    ∀ x o', LeanHeap.ofList l x = none → LeanHeap.ofList ((p, o) :: l) x = some o' →
      ObjAt A (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) x o' ∧
        ZeroPadded (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) x o' := by
  intro x o' h0 h1
  by_cases e : x = p
  · subst e
    simp only [LeanHeap.ofList, List.lookup, beq_self_eq_true, Option.some.injEq] at h1
    subst h1; exact ⟨hobj, hpad⟩
  · rw [lookup_cons_ne e] at h1; exact nomatch h0.symm.trans h1

theorem objQ : ObjAt A (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) q (qN cq) :=
  objAt0 hp (x := (q, qN cq)) (by simp [img0, imgQR, imgQ])
theorem objR : ObjAt A (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) r (rN cr) :=
  objAt0 hp (x := (r, rN cr)) (by simp [img0, imgQR, imgQ])
theorem objS : ObjAt A (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))) s (resN q r) :=
  objAt0 hp (x := (s, resN q r)) (by simp [img0, imgQR, imgQ])

theorem own16 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun z => (qN cq).2.refs.count z) (single q) (T15 cq cr q r s)
      (T16 cq cr q r s) .idle := by
  obtain ⟨h1, h2, -⟩ := hp.ne
  exact own_allocH W Ψ (step16_alloc hp) (fun _ => by rw [qN_refs]; exact Nat.zero_le _)
    (held_adopt h1 h2 List.not_mem_nil qN_refs)
    (reads_new (objQ hp) (ZeroPadded.of_not_ctor fun _ _ h => by simp [qN] at h))
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))

theorem own17 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun z => (rN cr).2.refs.count z) (single r) (T16 cq cr q r s)
      (T17 cq cr q r s) .idle := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, -⟩ := hp.ne
  exact own_allocH W Ψ (step17_alloc hp) (fun _ => by rw [rN_refs]; exact Nat.zero_le _)
    (held_adopt h3 h4 (by simp [Ne.symm h7]) rN_refs)
    (reads_new (objR hp) (ZeroPadded.of_not_ctor fun _ _ h => by simp [rN] at h))
    (stQ_of (by rw [lookup_cons_ne (Ne.symm h1)]; rfl) (by rw [lookup_cons_ne (Ne.symm h2)]; rfl))

theorem own18 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun z => (resN q r).2.refs.count z) (single s) (T17 cq cr q r s)
      (T18 cq cr q r s) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact own_allocH W Ψ (step18_alloc hp)
    (fun z => by
      rw [resN_refs hp]
      change _ ≤ heldB [(ya, 1), (xa, 0)] [r, q] z
      by_cases e1 : z = q
      · subst e1
        rw [heldB_os (by simp [h1, h2]) (by simp), show [z, r].count z = 1 by simp [Ne.symm h7]]
        exact Nat.le_refl _
      · by_cases e2 : z = r
        · subst e2
          rw [heldB_os (by simp [h3, h4]) (by simp), show [q, z].count z = 1 by simp [h7]]
          exact Nat.le_refl _
        · rw [List.count_eq_zero.2 (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e1, e2⟩)]
          exact Nat.zero_le _)
    (held_pair ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ h7 h8 h9 (resN_refs hp))
    (reads_new (objS hp) pad_pair)
    (stQ_of (by rw [lookup_cons_ne (Ne.symm h3), lookup_cons_ne (Ne.symm h1)]; rfl)
      (by rw [lookup_cons_ne (Ne.symm h4), lookup_cons_ne (Ne.symm h2)]; rfl))

theorem priv16 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun z => (qN cq).2.refs.count z) (single q) (T15 cq cr q r s)
      (T16 cq cr q r s) .idle (cy f 12) (cy f 12) := by
  obtain ⟨h1, h2, -⟩ := hp.ne
  exact priv_adoptG W (roles12 f hf') (notLand12 f hf') (step16_alloc hp) (raw12 f hf')
    (none_l₀ h1 h2) (objQ hp) [xa, ya] (heap12 f hf') (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨Ne.symm h2, by rw [heldB_x, heldB_x], by rw [heldB_x, heldB_x], List.not_mem_nil⟩
      · exact ⟨Ne.symm h1, by rw [heldB_y, heldB_y], by rw [heldB_y, heldB_y], List.not_mem_nil⟩)

theorem priv17 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun z => (rN cr).2.refs.count z) (single r) (T16 cq cr q r s)
      (T17 cq cr q r s) .idle (cy f 12) (cy f 12) := by
  obtain ⟨-, -, h3, h4, -, -, h7, -⟩ := hp.ne
  exact priv_adoptG W (roles12 f hf') (notLand12 f hf') (step17_alloc hp) (raw12 f hf')
    (by rw [lookup_cons_ne (Ne.symm h7)]; exact none_l₀ h3 h4) (objR hp) [xa, ya] (heap12 f hf')
    (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨Ne.symm h4, by rw [heldB_x, heldB_x], by rw [heldB_x, heldB_x], List.not_mem_nil⟩
      · exact ⟨Ne.symm h3, by rw [heldB_y, heldB_y], by rw [heldB_y, heldB_y], List.not_mem_nil⟩)

theorem priv18 (f : GcdFin) (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun z => (resN q r).2.refs.count z) (single s) (T17 cq cr q r s)
      (T18 cq cr q r s) .idle (cy f 12) (cy f 12) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact priv_adoptG W (roles12 f hf') (notLand12 f hf') (step18_alloc hp) (raw12 f hf')
    (by rw [lookup_cons_ne (Ne.symm h9), lookup_cons_ne (Ne.symm h8)]; exact none_l₀ h5 h6) (objS hp)
    [xa, ya] (heap12 f hf') (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨Ne.symm h6, by rw [heldB_x, heldB_x], by rw [heldB_x, heldB_x], by
          simp [resN, ObjBody.fields, Ne.symm h2, Ne.symm h4]⟩
      · exact ⟨Ne.symm h5, by rw [heldB_y, heldB_y], by rw [heldB_y, heldB_y], by
          simp [resN, ObjBody.fields, Ne.symm h1, Ne.symm h3]⟩)
end Placed2

/-! ## 19–29. The result retired, the new state `[y, 0]`, the exit

From the cut before `bindRes` on, both branches' words agree. -/

/-- The word after the finish's drops, at either branch. -/
def wT : List GcdAct :=
  [.bindRes, .retireRes, .dec .quot .free, .initSlot0, .readopt, .inc .st0 .skip, .retireFinal,
    .dec .fin0 .whole, .retireZero, .linkZero, .freeFinal, .freeZero]

theorem word_drop (f : GcdFin) : (word f).drop 12 = wT := by cases f <;> rfl

def cw (k : Nat) : GcdCursor := GcdCursor.start (wT.drop k)

/-- The cut before `bindRes`: `Y` alone bound. -/
def c12 : GcdCursor := { cw 0 with y := some ya, vals := some (xV, yV) }

theorem cy_eq (f : GcdFin) : cy f 12 = c12 := by cases f <;> rfl

theorem heapOps_gN : gN.heapOps = [xa, ya] := by
  simp [GcdArgs.heapOps, gN, not_small_x, not_small_y]

/-- The holdings of an operand-free list of distinct references. -/
theorem count_one {l : List Nat} {a : Nat} (hnd : l.Nodup) (h : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    by_cases e : a = b
    · subst e; rw [List.count_eq_zero.2 hnd.1]; simp
    · rw [ih hnd.2 ((List.mem_cons.1 h).resolve_left e)]; simp [Ne.symm e]

theorem heldB_eval {m n : Nat} {os : List Nat} (hnd : os.Nodup)
    (z : Nat) : heldB [(ya, m), (xa, n)] os z = if z = ya then m else if z = xa then n else os.count z := by
  by_cases e1 : z = ya
  · subst e1; rw [heldB_y]; simp
  by_cases e2 : z = xa
  · subst e2; rw [heldB_x]; simp [show xa ≠ ya by decide]
  simp only [e1, e2, ↓reduceIte]
  by_cases hz : z ∈ os
  · rw [heldB_os (by simp [e1, e2]) hz, count_one hnd hz]
  · rw [heldB_out (by simp [e1, e2]) hz, List.count_eq_zero.2 hz]

/-- A cursor's roles from its addresses' alignment and its blocks'
distinctness. -/
theorem roles_of {cur : GcdCursor} (h1 : ∀ b ∈ cur.addrs gN, b % 8 = 0) (h2 : cur.blocks.Nodup)
    (h3 : ∀ q ∈ cur.blocks, q ∉ cur.refs gN) : GcdRoles gN cur :=
  ⟨fun b hb => by unfold IsScalar; have := h1 b hb; omega, h2, h3⟩

theorem lookup_self {l : List (Nat × Obj)} {p : Nat} {o : Obj} :
    LeanHeap.ofList ((p, o) :: l) p = some o := by
  simp [LeanHeap.ofList, List.lookup]

/-- The operands, behind objects at other addresses. -/
theorem look_pre (pre : List (Nat × Obj)) (h : ∀ x ∈ pre, x.1 ≠ ya ∧ x.1 ≠ xa) :
    LeanHeap.ofList (pre ++ l₀) ya = some yObj ∧ LeanHeap.ofList (pre ++ l₀) xa = some xObj := by
  induction pre with
  | nil => exact ⟨lookY (.inl rfl), lookX (.inl rfl)⟩
  | cons x pre ih =>
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨a, o⟩ := x
    exact ⟨by rw [List.cons_append, lookup_cons_ne (Ne.symm h1)]; exact ih1,
      by rw [List.cons_append, lookup_cons_ne (Ne.symm h2)]; exact ih2⟩

/-- The pair `[y, rem]`, slot 0 the divisor. -/
def pairYR (r : Nat) : Obj := (hP, .ctor [ya, r] [])
/-- The zero after `linkZero`: its header's low 48 bits cleared. -/
def rZ (cr : Nat) : Obj := (hN 0, .sarray cr [])

theorem pairYR_extent {r : Nat} : (pairYR r).extent = 24 := by
  simp [pairYR, Obj.extent, align8, Layout.ctorObjsOff]

def img2 (cq cr q r s : Nat) : List (Nat × Obj) :=
  imgQR (cq := cq) (cr := cr) (q := q) (r := r) ++ [(s, pairYR r)]
def img3 (cq cr q r s : Nat) : List (Nat × Obj) := imgQ (cq := cq) (q := q) ++ [(r, rZ cr), (s, pairYR r)]

/-! The states. -/
def T19 (cq cr q r s : Nat) : RunState :=
  rs2 ((r, rN cr) :: (q, qN cq) :: l₀) [bs s] (br cr r :: bq cq q :: B₀)
    (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) [bs s] 1 0 [q, r]
def T20 (cq cr q r s : Nat) : RunState :=
  rs2 ((r, rN cr) :: l₀) [bs s] (br cr r :: B₀) (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s))
    [bs s] 1 0 [r]
def T21 (cq cr q r s : Nat) : RunState :=
  rs2 ((r, rN cr) :: l₀) [bs s] (br cr r :: B₀) (img2 cq cr q r s) [bs s] 1 0 [r]
def T22 (cq cr q r s : Nat) (m : Nat) : RunState :=
  rs2 ((s, pairYR r) :: (r, rN cr) :: l₀) [] (bs s :: br cr r :: B₀) (img2 cq cr q r s) [] m 0 [s]
def T24 (cq cr q r s : Nat) (m : Nat) : RunState :=
  rs2 ((r, rN cr) :: l₀) [bs s] (br cr r :: B₀) (img2 cq cr q r s) [bs s] m 0 [r]
def T26 (cq cr q r s : Nat) : RunState :=
  rs2 l₀ [br cr r, bs s] B₀ (img2 cq cr q r s) [br cr r, bs s] 1 0 []
def T27 (cq cr q r s : Nat) (P : List (Nat × Nat)) : RunState :=
  rs2 l₀ P B₀ (img3 cq cr q r s) P 1 0 []

/-! The cursors. -/
def c12r (q r s : Nat) : GcdCursor := { c12 with res := some (.live s q r) }
def c19 (q r s : Nat) : GcdCursor :=
  { cw 2 with y := some ya, vals := some (xV, yV), res := some (.retired s 24), quot := some q,
              rem := some r }
def c20 (r s : Nat) (k : Nat) : GcdCursor :=
  { cw k with y := some ya, vals := some (xV, yV), res := some (.retired s 24), rem := some r }
def c22 (r s : Nat) : GcdCursor := { cw 5 with st := some (.live s ya r) }
def c23 (r s : Nat) : GcdCursor := { cw 6 with st := some (.live s ya r), resv := some ya }
def c24 (r s : Nat) : GcdCursor :=
  { cw 7 with st := some (.retired s 24), fin0 := some ya, zero := some (.live r), resv := some ya }
def c25 (r s : Nat) : GcdCursor :=
  { cw 8 with st := some (.retired s 24), zero := some (.live r), resv := some ya }
def c26 (cr r s : Nat) (k : Nat) : GcdCursor :=
  { cw k with st := some (.retired s 24), zero := some (.retired r (24 + cr)), resv := some ya }
def c28 (cr r : Nat) : GcdCursor := { cw 11 with zero := some (.retired r (24 + cr)), resv := some ya }
def c29 : GcdCursor := { cw 12 with resv := some ya }

theorem c29_final : c29 = GcdCursor.final (some ya) := rfl

section Tail


variable {cq cr q r s : Nat} (hp : Place A cq cr q r s)
include hp

theorem Place.m8 : q % 8 = 0 ∧ r % 8 = 0 ∧ s % 8 = 0 := ⟨hp.oq.2.1, hp.or.2.1, hp.os.2.1⟩

theorem Place.ptr : IsObjPtr q ∧ IsObjPtr r ∧ IsObjPtr s := by
  have ht : A.top = 2 ^ 48 := rfl
  have := hp.oq; have := hp.or; have := hp.os
  unfold ObjAddrOK at *; unfold IsObjPtr; omega

/-! ### 19. The result bound and retired (`bindRes`, `retireRes`) -/

omit hp in
theorem held_unpair {m n : Nat} (hq : q ≠ ya ∧ q ≠ xa) (hr : r ≠ ya ∧ r ≠ xa)
    (hs : s ≠ ya ∧ s ≠ xa) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hrefs : (resN q r).2.refs = [q, r]) :
    heldB [(ya, m), (xa, n)] [q, r] =
      fun z => heldB [(ya, m), (xa, n)] [s] z + (resN q r).2.refs.count z - single s z := by
  funext z
  rw [hrefs, heldB_eval (by simp [hqr]), heldB_eval (by simp)]
  simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  (repeat' split) <;> omega

omit hp in
theorem bigNatBytes_zero : bigNatBytes 0 = [] := by decide

theorem gv_q {l : List (Nat × Obj)} (h : LeanHeap.ofList l q = some (qN cq)) :
    GcdVal (LeanHeap.ofList l) q (xV / yV) :=
  ⟨⟨hp.ptr.1, hN 1, cq, by rw [x_div_y, q_bytes]; exact h, rfl, rfl⟩,
    by rw [x_div_y, q_bytes, leBytes_length]; decide⟩

theorem gv_r {l : List (Nat × Obj)} (h : LeanHeap.ofList l r = some (rN cr)) :
    GcdVal (LeanHeap.ofList l) r (xV % yV) :=
  ⟨⟨hp.ptr.2.1, hN 1, cr, by rw [x_mod_y, bigNatBytes_zero]; exact h, rfl, rfl⟩,
    by rw [x_mod_y, bigNatBytes_zero]; decide⟩

theorem step19_alloc :
    AllocStep A (single s) (fun z => (resN q r).2.refs.count z) (T18 cq cr q r s).g (T19 cq cr q r s).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact .retire (p := s) (o := resN q r) lookup_self rfl
    (by show 1 ≤ heldB _ [s] s; rw [heldB_os (by simp [h5, h6]) List.mem_cons_self]; exact Nat.le_refl _)
    (by rw [resN_extent]; exact List.mem_cons_self) (StaleOnly.nil _) (fun _ h => by cases h)
    (by
      show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _
      rw [retire_ofList, resN_extent]
      simp [l₀, h8, h9, Ne.symm h5, Ne.symm h6])
    rfl (held_unpair ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ h7 h8 h9 (resN_refs hp)) rfl rfl rfl
    (by rw [resN_extent]; rfl) rfl (objS hp)

theorem own19 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single s) (fun z => (resN q r).2.refs.count z) (T18 cq cr q r s)
      (T19 cq cr q r s) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(s, resN q r), (r, rN cr), (q, qN cq)] (by simp [h1, h2, h3, h4, h5, h6])
  exact own_allocH W Ψ (step19_alloc hp)
    (fun z => by
      by_cases e : z = s
      · subst e; rw [single_self, heldB_os (by simp [h5, h6]) List.mem_cons_self]; exact Nat.le_refl _
      · rw [single_ne e]; exact Nat.zero_le _)
    (held_unpair ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ h7 h8 h9 (resN_refs hp))
    (fun _ _ h0 h1 => (LeanObjectModelTests.GcdWitness.noNew h0 h1).elim) (stQ_of hl.1 hl.2)

theorem step19 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single s) (fun z => (resN q r).2.refs.count z) (T18 cq cr q r s)
      (T19 cq cr q r s) .idle c12 (c19 q r s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hl := look_pre [(s, resN q r), (r, rN cr), (q, qN cq)] (by simp [h1, h2, h3, h4, h5, h6])
  have hl' := look_pre [(r, rN cr), (q, qN cq)] (by simp [h1, h2, h3, h4])
  have hq : LeanHeap.ofList ((s, resN q r) :: (r, rN cr) :: (q, qN cq) :: l₀) q = some (qN cq) := by
    rw [lookup_cons_ne h8, lookup_cons_ne h7]; exact lookup_self
  have hr : LeanHeap.ofList ((s, resN q r) :: (r, rN cr) :: (q, qN cq) :: l₀) r = some (rN cr) := by
    rw [lookup_cons_ne h9]; exact lookup_self
  have hR : GcdRoles gN c12 := by
    refine roles_of ?_ ?_ ?_
    · simp [GcdCursor.addrs, GcdCursor.liveAddrs, GcdCursor.rawBlocks, GcdPair.liveAddrs,
        GcdPair.block, heapOps_gN, c12, cw, GcdCursor.start]
      omega
    · simp [GcdCursor.blocks, c12, cw, GcdCursor.start]
    · simp [GcdCursor.blocks, c12, cw, GcdCursor.start]
  have hA : s ∉ c12.addrs gN ∧ q ∉ c12.addrs gN ∧ r ∉ c12.addrs gN := by
    simp [GcdCursor.addrs, GcdCursor.liveAddrs, GcdCursor.rawBlocks, GcdPair.liveAddrs, GcdPair.block,
      heapOps_gN, c12, cw, GcdCursor.start]
    omega
  have hm : 1 ≤ (T18 cq cr q r s).mine s := by
    show 1 ≤ heldB _ [s] s; rw [heldB_os (by simp [h5, h6]) List.mem_cons_self]; exact Nat.le_refl _
  refine ⟨hR, .inl ⟨[.bindRes], .retireRes, c12r q r s, rfl, rfl,
    ⟨c12r q r s, ⟨rfl, s, q, r, hP, xV, yV, rfl, hA.1, hA.2.1, hA.2.2, Ne.symm h8, Ne.symm h9, hm,
      lookup_self, rfl, gv_q hp hq, gv_r hp hr, rfl⟩, rfl⟩,
    rfl, rfl, step19_alloc hp,
    rawKept_of (fun _ h => by simp [GcdCursor.rawBlocks, GcdPair.block, c12r, c12, cw, GcdCursor.start] at h),
    rfl, rfl, s, q, r, resN q r, rfl, lookup_self, rfl, rfl,
    (by show LeanHeap.ofList ((r, rN cr) :: (q, qN cq) :: l₀) s = none
        rw [lookup_cons_ne (Ne.symm h9), lookup_cons_ne (Ne.symm h8)]; exact none_l₀ h5 h6),
    (by rw [resN_extent]; exact List.mem_cons_self),
    keepsBut_of [xa, ya] (fun b hb hx => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c12r, c12, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢
      omega)
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact keeps_ofH (single_ne (Ne.symm h6))
            (by rw [resN_refs hp]; exact List.count_eq_zero.2 (by simp [Ne.symm h2, Ne.symm h4]))
            (hl'.2.trans hl.2.symm) (by rw [heldB_x, heldB_x]) (by rw [heldB_x, heldB_x])
            fun _ _ _ _ _ => rfl
        · exact keeps_ofH (single_ne (Ne.symm h5))
            (by rw [resN_refs hp]; exact List.count_eq_zero.2 (by simp [Ne.symm h1, Ne.symm h3]))
            (hl'.1.trans hl.1.symm) (by rw [heldB_y, heldB_y]) (by rw [heldB_y, heldB_y])
            fun _ _ _ _ _ => rfl),
    by rw [resN_extent]; rfl⟩⟩

/-! ### 20. The quotient freed -/

omit hp in
theorem yObj_rc : yObj.1.rc = 0 := rfl
omit hp in
theorem xObj_rc : xObj.1.rc = 0 := rfl
omit hp in
theorem yObj_refs : yObj.2.refs = [] := rfl
omit hp in
theorem xObj_refs : xObj.2.refs = [] := rfl
omit hp in
theorem qN_rc : (qN cq).1.rc = 1 := rfl
omit hp in
theorem rN_rc : (rN cr).1.rc = 1 := rfl

/-- Every pair of distinct addresses among the operands and the scratch
objects, as `==` facts. -/
theorem Place.beqs :
    (q == ya) = false ∧ (ya == q) = false ∧ (q == xa) = false ∧ (xa == q) = false ∧
    (r == ya) = false ∧ (ya == r) = false ∧ (r == xa) = false ∧ (xa == r) = false ∧
    (s == ya) = false ∧ (ya == s) = false ∧ (s == xa) = false ∧ (xa == s) = false ∧
    (q == r) = false ∧ (r == q) = false ∧ (q == s) = false ∧ (s == q) = false ∧
    (r == s) = false ∧ (s == r) = false ∧ (ya == xa) = false ∧ (xa == ya) = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact ⟨beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1), beq_false_of_ne h2, beq_false_of_ne (Ne.symm h2),
    beq_false_of_ne h3, beq_false_of_ne (Ne.symm h3), beq_false_of_ne h4, beq_false_of_ne (Ne.symm h4),
    beq_false_of_ne h5, beq_false_of_ne (Ne.symm h5), beq_false_of_ne h6, beq_false_of_ne (Ne.symm h6),
    beq_false_of_ne h7, beq_false_of_ne (Ne.symm h7), beq_false_of_ne h8, beq_false_of_ne (Ne.symm h8),
    beq_false_of_ne h9, beq_false_of_ne (Ne.symm h9), rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem check19 :
    Check ((r, rN cr) :: (q, qN cq) :: l₀) ([(ya, 1 + 1), (xa, 0 + 1)] ++ [q, r].map fun z => (z, 1)) [] [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hb := hp.beqs
  unfold Check UnrefCheck
  simp [edgesFrom, heldOf, LeanHeap.ofList, List.lookup, l₀, rawCount, ledgerAt, yObj_rc, xObj_rc,
    yObj_refs, xObj_refs, qN_rc, rN_rc, qN_refs, rN_refs, hb, h1, h2, h3, h4, h7, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4, Ne.symm h7]
  decide

/-- The cursors' facts: every bound address an object address, the
blocks distinct and apart from the references. -/
macro "roles_tac" : tactic => `(tactic| (refine roles_of ?_ ?_ ?_ <;>
  simp [GcdCursor.addrs, GcdCursor.liveAddrs, GcdCursor.rawBlocks, GcdCursor.blocks, GcdCursor.refs,
    GcdPair.liveAddrs, GcdPair.block, heapOps_gN, c12, c12r, c19, c20, c22, c23, c24, c25, c26, c28, c29,
    cw, GcdCursor.start] <;> omega))

omit hp in
/-- A sublist of a checked list, closed under its references, is checked. -/
theorem HeapListOK.sub {l l' : List (Nat × Obj)} (h : HeapListOK A l) (hsub : ∀ x ∈ l', x ∈ l)
    (hrefs : ∀ p ∈ l', ∀ r ∈ p.2.2.refs, (l'.lookup r).isSome) : HeapListOK A l' :=
  ⟨fun p hp => h.1 p (hsub p hp), hrefs, fun p hp q hq => h.2.2 p (hsub p hp) q (hsub q hq)⟩

set_option linter.unusedSimpArgs false in
theorem nd19 : (((r, rN cr) :: (q, qN cq) :: l₀).map (·.1)).Nodup := by
  have hb := hp.beqs; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  simp [l₀, h1, h2, h3, h4, h7, Ne.symm h7]; decide

theorem nd20 : (((r, rN cr) :: l₀).map (·.1)).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  simp [l₀, h3, h4]; decide

theorem look20 {c : Nat} (hc : c ≠ q) :
    LeanHeap.ofList ((r, rN cr) :: l₀) c = LeanHeap.ofList ((r, rN cr) :: (q, qN cq) :: l₀) c := by
  by_cases e : c = r
  · subst e; rw [lookup_self, lookup_self]
  · rw [lookup_cons_ne e, lookup_cons_ne e, lookup_cons_ne hc]

theorem hq19 : LeanHeap.ofList ((r, rN cr) :: (q, qN cq) :: l₀) q = some (qN cq) := by
  rw [lookup_cons_ne hp.ne.2.2.2.2.2.2.1]; exact lookup_self

theorem gone20 : LeanHeap.ofList ((r, rN cr) :: l₀) q = none := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  rw [lookup_cons_ne h7]; exact none_l₀ h1 h2

theorem del20 : Deletion (.ofList ((r, rN cr) :: (q, qN cq) :: l₀)) q [q] (.ofList ((r, rN cr) :: l₀)) where
  nodup := by simp
  head := rfl
  lifo := ⟨1, by unfold delLoop; rw [hq19 hp]; rfl⟩
  order := by
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi
    exact ⟨qN cq, hq19 hp, by simp [edgesFrom]; rfl⟩
  freed := fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact gone20 hp
  survivors := fun c o hc hF => by
    have hne : c ≠ q := fun e => hF (by simp [e])
    refine ⟨o.1.rc, ?_, by rw [look20 hp hne, hc]⟩
    simp [edgesFrom, hq19 hp, qN_refs, decN]
  absent := fun c h => by
    by_cases e : c = q
    · subst e; exact gone20 hp
    · rw [look20 hp e]; exact h

set_option linter.unusedSimpArgs false in
theorem drop20 : DecRef q (T19 cq cr q r s).g.V (T19 cq cr q r s).g.rd
    (.ok ((T20 cq cr q r s).g.V, (T20 cq cr q r s).g.rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  refine ⟨qN cq, hq19 hp, [q], .ofList ((r, rN cr) :: l₀), del20 hp, ?_, fun _ _ _ _ => rfl,
    fun c o o' h h' hne => absurd ?_ hne⟩
  · show AllocView.mk _ _ _ = AllocView.mk _ _ _
    simp [T19, rsH, gsH, l₀, B₀, br, bq, List.filter_cons, h7, Ne.symm h7, Ne.symm h1, Ne.symm h2]
  · have hc : c ≠ q := fun e => by subst e; rw [gone20 hp] at h'; cases h'
    change LeanHeap.ofList ((r, rN cr) :: l₀) c = some o' at h'
    change LeanHeap.ofList ((r, rN cr) :: (q, qN cq) :: l₀) c = some o at h
    rw [look20 hp hc, h] at h'; cases h'; rfl

set_option linter.unusedSimpArgs false in
theorem ok19 : HeapListOK A ((r, rN cr) :: (q, qN cq) :: l₀) :=
  HeapListOK.sub (img0_ok hp) (fun x hx => by
    simp only [img0, imgQR, imgQ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | hx <;> simp_all)
    (fun p hp' z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | hp'
      · simp [rN_refs] at hz
      · simp [qN_refs] at hz
      · rcases mem_l₀ hp' with rfl | rfl
        · simp [yObj_refs] at hz
        · simp [xObj_refs] at hz)

set_option linter.unusedSimpArgs false in
theorem wf19 : (T19 cq cr q r s).g.V.WF A (T19 cq cr q r s).g.rd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have ht : A.top = 2 ^ 48 := rfl
  have := hp.oq; have := hp.or; have := hp.os; have := hp.qy; have := hp.qx; have := hp.ry
  have := hp.rx; have := hp.sy; have := hp.sx; have := hp.qr; have := hp.qs; have := hp.rs
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hb := hp.beqs
  refine wf_of _ _ _ _ (nd19 hp) (ok19 hp) (img0_nd hp) (img0_ok hp) (fun x hx => by
    simp only [img0, imgQR, imgQ, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | hx <;> simp_all) ?_
  have ht' : AddrProfile.aarch64_va48.top = 2 ^ 48 := rfl
  unfold ViewCheck ObjAddrOK at *
  simp [ht', l₀, List.lookup, yObj_extent, xObj_extent, qN_extent, rN_extent, hb, h7, h8, h9, Ne.symm h7,
    Ne.symm h8, Ne.symm h9, Ne.symm h3, Ne.symm h4, Ne.symm h1, Ne.symm h2, Ne.symm h5, Ne.symm h6]
  omega

set_option linter.unusedSimpArgs false in
theorem check20 :
    Check ((r, rN cr) :: l₀) ([(ya, 1 + 1), (xa, 0 + 1)] ++ [r].map fun z => (z, 1)) [] [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hb := hp.beqs
  unfold Check UnrefCheck
  simp [edgesFrom, heldOf, LeanHeap.ofList, List.lookup, l₀, rawCount, ledgerAt, yObj_rc, xObj_rc,
    yObj_refs, xObj_refs, rN_rc, rN_refs, hb, h3, h4, Ne.symm h3, Ne.symm h4]
  decide

theorem held20 {m n : Nat} :
    heldB [(ya, m), (xa, n)] [r] = fun z => heldB [(ya, m), (xa, n)] [q, r] z + 0 - single q z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  funext z
  rw [heldB_eval (by simp), heldB_eval (by simp [h7])]
  simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  (repeat' split) <;> omega

theorem env20 : EnvPrimX A (single q) (fun _ => 0) (T19 cq cr q r s).g (T20 cq cr q r s).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have ht : A.top = 2 ^ 48 := rfl
  have := hp.oq; have := hp.or
  unfold ObjAddrOK at *
  have pre : DropPreGlobal A (T19 cq cr q r s).g.held (T19 cq cr q r s).g.held [] [] q
      (T19 cq cr q r s).g.V (T19 cq cr q r s).g.rd :=
    ⟨⟨globalCount_of_check (check19 hp), fun _ h => by cases h⟩, fun _ => Nat.le_refl _,
      by show 1 ≤ heldB _ [q, r] q; rw [heldB_os (by simp [h1, h2]) List.mem_cons_self]; exact Nat.le_refl _,
      DropLedgerOK.nil _ _, (wf19 hp).dropCountWords (by show (LeanHeap.ofList _ q).isSome; rw [hq19 hp]; rfl),
      (wf19 hp).dropFrees (frees_gen (nd19 hp) (fun p hp' => by
        simp only [l₀, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl
        · refine ⟨by rw [rN_extent]; simp, by omega, rfl⟩
        · refine ⟨by rw [qN_extent]; simp, by omega, rfl⟩
        · exact ⟨by simp, by decide, rfl⟩
        · exact ⟨by simp, by decide, rfl⟩))⟩
  have skips : DropSkips (T19 cq cr q r s).g.V.heap (T20 cq cr q r s).g.V.heap q [] :=
    .inr ⟨[q], del20 hp, by simp, fun c => by
      show 0 = deletionSkipped (.ofList ((r, rN cr) :: (q, qN cq) :: l₀)) [q] c
      unfold deletionSkipped
      cases LeanHeap.ofList ((r, rN cr) :: (q, qN cq) :: l₀) c with
      | none => rfl
      | some oc => simp [edgesFrom, hq19 hp, qN_refs]⟩
  exact ⟨.decRef (own := (T19 cq cr q r s).g.held) (L₂ := []) pre (drop20 hp) (by simp) skips, held20 hp, rfl,
    ⟨globalCount_of_check (check20 hp), fun _ h => by cases h⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem own20 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single q) (fun _ => 0) (T19 cq cr q r s) (T20 cq cr q r s) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(r, rN cr), (q, qN cq)] (by simp [h1, h2, h3, h4])
  exact own_primH W Ψ (env20 hp)
    (fun z => by
      by_cases e : z = q
      · subst e; rw [single_self, heldB_os (by simp [h1, h2]) List.mem_cons_self]; exact Nat.le_refl _
      · rw [single_ne e]; exact Nat.zero_le _)
    (held20 hp)
    (fun x hx => by
      by_cases e : x = q
      · subst e
        exact .inr (.root (.inl (by
          show 0 < heldB _ [x, r] x + _
          rw [heldB_os (by simp [h1, h2]) List.mem_cons_self]; omega)))
      · rcases hx with hx | hx
        · exact absurd (look20 hp e) hx
        · exact absurd hx (Nat.lt_irrefl 0))
    (stQ_of hl.1 hl.2)

theorem step20 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single q) (fun _ => 0) (T19 cq cr q r s) (T20 cq cr q r s) .idle
      (c19 q r s) (c20 r s 3) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c19 q r s) := by roles_tac
  exact ⟨hR, .inl ⟨[], .dec .quot .free, c19 q r s, rfl, rfl, rfl, q, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env20 hp, qN cq, hq19 hp, rfl, rfl, gone20 hp, rfl,
      (by show (q, (qN cq).extent) ∈ br cr r :: bq cq q :: B₀; rw [qN_extent]; simp), drop20 hp⟩, rfl⟩⟩

/-! ### 21. Slot 0 written with the divisor -/

omit hp in
/-- Two lists differing in one window agree outside it. -/
theorem agree_mid {a x x' c : List UInt8} (ha : a.length = 8) (hx : x.length = 8) (hx' : x'.length = 8) :
    ∀ i, (i < 8 ∨ 8 + 8 ≤ i) → (a ++ (x' ++ c))[i]? = (a ++ (x ++ c))[i]? := by
  intro i hi
  rcases hi with hi | hi
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hx, hx']

omit hp in
theorem enc_pair (a b : Nat) :
    Obj.encode (hP, ObjBody.ctor [a, b] []) = hdrBytes hP ++ (leBytes 8 a ++ leBytes 8 b) := by
  simp [Obj.encode, wordBytes]

omit hp in
theorem pairYR_refs (hr : ¬ r % 2 = 1) : (pairYR r).2.refs = [ya, r] := by
  have hy : ¬ ya % 2 = 1 := by decide
  rw [pairYR, ObjBody.refs_eq_filter]
  simp [ObjBody.fields, ObjBody.refWord, IsScalar, hr, hy]

theorem img2_ok : HeapListOK A (img2 cq cr q r s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hqr, hqs, hrs⟩ := hp.ne
  have hr2 : ¬ r % 2 = 1 := by have := hp.m8.2.1; omega
  refine (imgQR_ok hp).snoc (by rw [pairYR_extent]; exact hp.os)
    (resN_wf (q := ya) (by decide) hp.lt.2) trivial (fun w hw => .inr ?_) (fun x hx _ => ?_)
  · rw [pairYR_refs hr2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      rw [imgQR, imgQ, List.lookup_append, List.lookup_append, Option.isSome_or, Option.isSome_or] <;> simp [List.lookup, l₀]
  · rw [pairYR_extent]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases mem_l₀ hx with rfl | rfl
        · rw [yObj_extent]; exact hp.sy.symm
        · rw [xObj_extent]; exact hp.sx.symm
      · obtain rfl := List.mem_singleton.1 hx
        rw [qN_extent]; exact hp.qs
    · obtain rfl := List.mem_singleton.1 hx
      rw [rN_extent]; exact hp.rs

theorem img2_nd : ((img2 cq cr q r s).map (·.1)).Nodup := img0_nd hp

omit hp in
theorem w21 : WritesOnly (readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)))
    (readerOf (img2 cq cr q r s)) (s + Layout.ctorObjsOff) 8 := by
  rw [show img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s) =
      imgQR (cq := cq) (cr := cr) (q := q) (r := r) ++ (s, resN q r) :: [] from rfl,
    show img2 cq cr q r s = imgQR (cq := cq) (cr := cr) (q := q) (r := r) ++ (s, pairYR r) :: [] from rfl,
    show Layout.ctorObjsOff = 8 from rfl]
  refine readerOf_swap _ [] s (resN q r) (pairYR r) 8 8 ?_ ?_
  · rw [resN, pairYR, enc_pair, enc_pair]; simp
  · rw [resN, pairYR, enc_pair, enc_pair]
    exact agree_mid (hdrBytes_length _) (leBytes_length _ _) (leBytes_length _ _)

theorem word21 : WordAt (readerOf (img2 cq cr q r s)) (s + Layout.ctorObjsOff) ya := by
  have hl := img2_ok hp
  have h := readerOf_bytesAt (img2_nd hp) (fun r hr => (hl.1 r hr).2.1) hl.2.2
    (q := (s, pairYR r)) (by simp [img2])
  change BytesAt _ s (Obj.encode (hP, ObjBody.ctor [ya, r] [])) at h
  rw [enc_pair] at h
  have h' := (BytesAt.append.1 h).2
  rw [hdrBytes_length] at h'
  exact BytesAt.prefix h'

omit hp in
theorem step21_alloc : AllocStep A (fun _ => 0) (fun _ => 0) (T20 cq cr q r s).g (T21 cq cr q r s).g :=
  .init (p := s) (n := 24) (q := s + Layout.ctorObjsOff) (m := 8) List.mem_cons_self List.mem_cons_self
    (Nat.le_add_right _ _) (by show s + 8 + 8 ≤ s + 24; omega) rfl w21 rfl rfl rfl rfl rfl rfl

theorem own21 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (T20 cq cr q r s) (T21 cq cr q r s) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact own_allocH W Ψ step21_alloc (fun _ => Nat.zero_le _) rfl
    (fun _ _ h0 h1 => nomatch h0.symm.trans h1) (stQ_of hl.1 hl.2)

theorem step21 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (T20 cq cr q r s) (T21 cq cr q r s) .idle
      (c20 r s 3) (c20 r s 4) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have := hp.sy; have := hp.sx; have := hp.rs
  have hR : GcdRoles gN (c20 r s 3) := by roles_tac
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  simp only [List.cons_append, List.nil_append] at hl
  have hw : ∀ b o, LeanHeap.ofList ((r, rN cr) :: l₀) b = some o → (b = ya ∨ b = xa ∨ b = r) →
      ∀ x, b ≤ x → x < b + o.extent → readerOf (img2 cq cr q r s) x =
        readerOf (img0 (cq := cq) (cr := cr) (q := q) (r := r) (s := s)) x := by
    intro b o ho hb x hx1 hx2
    refine w21 x ?_
    have hc : Layout.ctorObjsOff = 8 := rfl
    rw [hc]
    rcases hb with rfl | rfl | rfl
    · rw [hl.1] at ho; cases ho; rw [yObj_extent] at hx2; omega
    · rw [hl.2] at ho; cases ho; rw [xObj_extent] at hx2; omega
    · rw [lookup_self] at ho; cases ho; rw [rN_extent] at hx2; omega
  exact ⟨hR, .inl ⟨[], .initSlot0, c20 r s 3, rfl, rfl, rfl, rfl, rfl, step21_alloc,
    keepsBut_of [xa, ya, r] (fun b hb _ => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c20, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        exact keeps_ofH rfl rfl rfl rfl rfl fun o ho => hw b o ho (by omega)),
    s, 24, ya, rfl, rfl, List.mem_cons_self, List.mem_cons_self,
    rawKept_of (fun b hb => by simpa [GcdCursor.rawBlocks, GcdPair.block, c20, cw, GcdCursor.start] using hb),
    rfl, w21, word21 hp, rfl, rfl, rfl, rfl⟩⟩

/-! ### 22–25. The new state `[y, 0]` adopted, the result reserved, the
final state retired, its slot 0 dropped -/

theorem pairYR_refs' : (pairYR r).2.refs = [ya, r] := pairYR_refs (by have := hp.m8.2.1; omega)

theorem refs22 {m n : Nat} (z : Nat) : (pairYR r).2.refs.count z ≤ heldB [(ya, m + 1), (xa, n)] [r] z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  rw [pairYR_refs' hp, heldB_eval (by simp)]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  (repeat' split) <;> omega

theorem held22 {m n : Nat} :
    heldB [(ya, m), (xa, n)] [s] =
      fun z => heldB [(ya, m + 1), (xa, n)] [r] z + single s z - (pairYR r).2.refs.count z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  funext z
  rw [pairYR_refs' hp, heldB_eval (by simp), heldB_eval (by simp)]
  simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  (repeat' split) <;> omega

theorem held24 {m n : Nat} :
    heldB [(ya, m + 1), (xa, n)] [r] =
      fun z => heldB [(ya, m), (xa, n)] [s] z + (pairYR r).2.refs.count z - single s z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  funext z
  rw [pairYR_refs' hp, heldB_eval (by simp), heldB_eval (by simp)]
  simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  (repeat' split) <;> omega

theorem objYR : ObjAt A (readerOf (img2 cq cr q r s)) s (pairYR r) :=
  objAt_img (img2_nd hp) (img2_ok hp) (q := (s, pairYR r)) (by simp [img2])

theorem rcY2 : BytesAt (readerOf (img2 cq cr q r s)) ya (rcBytes 0) :=
  rcBytes_img (o := yObj) (img2_nd hp) (img2_ok hp) (by simp [img2, imgQR, imgQ, l₀]) rfl

set_option linter.unusedSimpArgs false in
theorem check23 :
    Check ((s, pairYR r) :: (r, rN cr) :: l₀) ([(ya, 1 + 1), (xa, 0 + 1)] ++ [s].map fun z => (z, 1)) [] [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hb := hp.beqs
  have hpr := pairYR_refs' hp
  have hrc : (pairYR r).1.rc = 1 := rfl
  unfold Check UnrefCheck
  simp [edgesFrom, heldOf, LeanHeap.ofList, List.lookup, l₀, rawCount, ledgerAt, yObj_rc, xObj_rc,
    yObj_refs, xObj_refs, rN_rc, rN_refs, hpr, hrc, hb, h3, h4, h5, h6, h9, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6, Ne.symm h9]
  decide

theorem step22_alloc :
    AllocStep A (fun z => (pairYR r).2.refs.count z) (single s) (T21 cq cr q r s).g (T22 cq cr q r s 0).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact .adopt (p := s) (o := pairYR r) (by rw [pairYR_extent]; exact List.mem_cons_self)
    (by rw [pairYR_extent]; exact List.mem_cons_self)
    (by show LeanHeap.ofList ((r, rN cr) :: l₀) s = none
        rw [lookup_cons_ne (Ne.symm h9)]; exact none_l₀ h5 h6)
    (resN_wf (q := ya) (by decide) hp.lt.2) rfl (refs22 hp (m := 1) (n := 0 + 1))
    (by show AllocView.mk _ _ _ = (AllocView.mk _ _ _).publish _ _; rw [publish_ofList, pairYR_extent]; simp)
    rfl (held22 hp (m := 0 + 1) (n := 0 + 1)) rfl rfl rfl (by rw [pairYR_extent]; show [] = [(s, 24)].erase (s, 24); simp) rfl trivial

theorem own22 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun z => (pairYR r).2.refs.count z) (single s) (T21 cq cr q r s)
      (T22 cq cr q r s 0) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact own_allocH W Ψ (step22_alloc hp) (refs22 hp (m := 0) (n := 0)) (held22 hp (m := 0) (n := 0))
    (fun x o h0 h1 => by
      by_cases e : x = s
      · subst e; rw [lookup_self] at h1; cases h1; exact ⟨objYR hp, pad_pair⟩
      · rw [lookup_cons_ne e] at h1; exact nomatch h0.symm.trans h1)
    (stQ_of hl.1 hl.2)

theorem step22 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun z => (pairYR r).2.refs.count z) (single s) (T21 cq cr q r s)
      (T22 cq cr q r s 0) .idle (c20 r s 4) (c22 r s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c20 r s 4) := by roles_tac
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  have hl' := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  exact ⟨hR, .inl ⟨[], .readopt, c20 r s 4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, s, 24, ya, r, hP, rfl, rfl, rfl,
    rawKept_of (fun b hb => by simpa [GcdCursor.rawBlocks, GcdPair.block, c20, cw, GcdCursor.start] using hb),
    keepsBut_of [xa] (fun b hb hx => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c20, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢
      omega)
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        exact keeps_ofH
          (by rw [pairYR_refs' hp]; exact List.count_eq_zero.2 (by simp [Ne.symm h4, show xa ≠ ya by decide]))
          (single_ne (Ne.symm h6))
          (hl'.2.trans hl.2.symm) (by rw [heldB_x, heldB_x]) (by rw [heldB_x, heldB_x])
          fun _ _ _ _ _ => rfl),
    ⟨step22_alloc hp,
      (by rw [show (T21 cq cr q r s).g.V.heap s = LeanHeap.ofList ((r, rN cr) :: l₀) s from rfl,
        lookup_cons_ne (Ne.symm h9)]; exact none_l₀ h5 h6), lookup_self⟩,
    rfl, pairYR_extent, rfl⟩⟩

theorem env23 : EnvPrimX A (fun _ => 0) (single ya) (T22 cq cr q r s 0).g (T22 cq cr q r s 1).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  exact inc_env0 hl.1 rfl (by decide) (by rw [yObj_extent]; decide) (rcY2 hp) (hY_inc (0 + 1) (0 + 1) [s])
    ⟨globalCount_of_check (check23 hp), fun _ h => by cases h⟩

theorem inc23 : IncRefN ya 1 (T22 cq cr q r s 0).g.V (T22 cq cr q r s 0).g.rd
    (.ok ((T22 cq cr q r s 1).g.V, (T22 cq cr q r s 1).g.rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  show RcUpdate (fun rc => incRefN rc 1) ya _ _ _ _
  exact rcUpdate0 hl.1 rfl (rcY2 hp) (by decide)

theorem own23 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (single ya) (T22 cq cr q r s 0) (T22 cq cr q r s 1) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  exact own_primH W Ψ (env23 hp) (fun _ => Nat.zero_le _) (hY_inc 0 0 [s])
    (access_op (.inl rfl) fun _ h => single_ne h) (stQ_of hl.1 hl.2)

theorem step23 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (single ya) (T22 cq cr q r s 0) (T22 cq cr q r s 1) .idle
      (c22 r s) (c23 r s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c22 r s) := by roles_tac
  have hl := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  exact ⟨hR, .inl ⟨[], .inc .st0 .skip, c22 r s, rfl, rfl, rfl, ya, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env23 hp, ⟨yObj, hl.1, .inl rfl⟩, inc23 hp⟩, rfl⟩⟩

theorem step24_alloc :
    AllocStep A (single s) (fun z => (pairYR r).2.refs.count z) (T22 cq cr q r s 1).g (T24 cq cr q r s 2).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact .retire (p := s) (o := pairYR r) lookup_self rfl
    (by show 1 ≤ heldB _ [s] s; rw [heldB_os (by simp [h5, h6]) List.mem_cons_self]; exact Nat.le_refl _)
    (by rw [pairYR_extent]; exact List.mem_cons_self) (StaleOnly.nil _) (fun _ h => by cases h)
    (by
      show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _
      rw [retire_ofList, pairYR_extent]
      simp [l₀, h9, Ne.symm h5, Ne.symm h6])
    rfl (held24 hp (m := 1 + 1) (n := 0 + 1)) rfl rfl rfl (by rw [pairYR_extent]; rfl) rfl (objYR hp)

theorem own24 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single s) (fun z => (pairYR r).2.refs.count z) (T22 cq cr q r s 1)
      (T24 cq cr q r s 2) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  exact own_allocH W Ψ (step24_alloc hp)
    (fun z => by
      by_cases e : z = s
      · subst e; rw [single_self, heldB_os (by simp [h5, h6]) List.mem_cons_self]; exact Nat.le_refl _
      · rw [single_ne e]; exact Nat.zero_le _)
    (held24 hp (m := 1) (n := 0))
    (fun _ _ h0 h1 => (LeanObjectModelTests.GcdWitness.noNew h0 h1).elim) (stQ_of hl.1 hl.2)

theorem step24 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single s) (fun z => (pairYR r).2.refs.count z) (T22 cq cr q r s 1)
      (T24 cq cr q r s 2) .idle (c23 r s) (c24 r s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c23 r s) := by roles_tac
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  have hl' := look_pre [(s, pairYR r), (r, rN cr)] (by simp [h3, h4, h5, h6])
  exact ⟨hR, .inl ⟨[], .retireFinal, c23 r s, rfl, rfl, rfl, rfl, rfl, step24_alloc hp,
    rawKept_of (fun _ h => by simp [GcdCursor.rawBlocks, GcdPair.block, c23, cw, GcdCursor.start] at h),
    rfl, rfl, s, ya, r, pairYR r, rfl, lookup_self, rfl, rfl,
    (by show LeanHeap.ofList ((r, rN cr) :: l₀) s = none
        rw [lookup_cons_ne (Ne.symm h9)]; exact none_l₀ h5 h6),
    (by rw [pairYR_extent]; exact List.mem_cons_self),
    keepsBut_of [xa] (fun b hb hx => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c23, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢
      omega)
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        exact keeps_ofH (single_ne (Ne.symm h6))
          (by rw [pairYR_refs' hp]; exact List.count_eq_zero.2 (by simp [Ne.symm h4, show xa ≠ ya by decide]))
          (hl.2.trans hl'.2.symm) (by rw [heldB_x, heldB_x]) (by rw [heldB_x, heldB_x])
          fun _ _ _ _ _ => rfl),
    by rw [pairYR_extent]; rfl⟩⟩

theorem env25 : EnvPrimX A (single ya) (fun _ => 0) (T24 cq cr q r s 2).g (T24 cq cr q r s 1).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact dec_env0 hl.1 rfl (by decide) (by rw [yObj_extent]; decide) (rcY2 hp)
    (by show 1 ≤ heldB [(ya, 2 + 1), (xa, 0 + 1)] [r] ya; rw [heldB_y]; omega)
    (hY_dec (1 + 1) (0 + 1) [r]) ⟨globalCount_of_check (check20 hp), fun _ h => by cases h⟩

theorem own25 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single ya) (fun _ => 0) (T24 cq cr q r s 2) (T24 cq cr q r s 1) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact own_primH W Ψ (env25 hp) (fun z => by
      by_cases e : z = ya
      · subst e; rw [single_self, heldB_y]; omega
      · rw [single_ne e]; exact Nat.zero_le _)
    (hY_dec 1 0 [r]) (access_op (.inl rfl) fun _ _ => rfl) (stQ_of hl.1 hl.2)

theorem step25 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single ya) (fun _ => 0) (T24 cq cr q r s 2) (T24 cq cr q r s 1) .idle
      (c24 r s) (c25 r s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c24 r s) := by roles_tac
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact ⟨hR, .inl ⟨[], .dec .fin0 .whole, c24 r s, rfl, rfl, rfl, ya, rfl,
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, env25 hp, yObj, 0, hl.1, rfl, .inr rfl,
      (setRc_op hl.1 rfl).symm⟩, rfl⟩⟩

/-! ### 26–29. The zero retired and linked, the pair's block freed, then
the zero's -/

theorem held26 {m n : Nat} :
    heldB [(ya, m), (xa, n)] [] = fun z => heldB [(ya, m), (xa, n)] [r] z + (rN cr).2.refs.count z - single r z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  funext z
  rw [rN_refs, heldB_eval (by simp), heldB_eval (by simp)]
  simp only [single, List.count_cons, List.count_nil, beq_iff_eq]
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  (repeat' split) <;> omega

theorem objR2 : ObjAt A (readerOf (img2 cq cr q r s)) r (rN cr) :=
  objAt_img (img2_nd hp) (img2_ok hp) (q := (r, rN cr)) (by simp [img2, imgQR])

theorem step26_alloc :
    AllocStep A (single r) (fun z => (rN cr).2.refs.count z) (T24 cq cr q r s 1).g (T26 cq cr q r s).g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  exact .retire (p := r) (o := rN cr) lookup_self rfl
    (by show 1 ≤ heldB _ [r] r; rw [heldB_os (by simp [h3, h4]) List.mem_cons_self]; exact Nat.le_refl _)
    (by rw [rN_extent]; exact List.mem_cons_self) (StaleOnly.nil _) (fun _ h => by cases h)
    (by
      show AllocView.mk _ _ _ = (AllocView.mk _ _ _).retire _ _
      rw [retire_ofList, rN_extent]
      simp [l₀, Ne.symm h3, Ne.symm h4])
    rfl (held26 hp (m := 1 + 1) (n := 0 + 1)) rfl rfl rfl (by rw [rN_extent]; rfl) rfl (objR2 hp)

theorem own26 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (single r) (fun z => (rN cr).2.refs.count z) (T24 cq cr q r s 1)
      (T26 cq cr q r s) .idle := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact own_allocH W Ψ (step26_alloc hp)
    (fun z => by
      by_cases e : z = r
      · subst e; rw [single_self, heldB_os (by simp [h3, h4]) List.mem_cons_self]; exact Nat.le_refl _
      · rw [single_ne e]; exact Nat.zero_le _)
    (held26 hp (m := 1) (n := 0))
    (fun _ _ h0 h1 => (LeanObjectModelTests.GcdWitness.noNew h0 h1).elim) (stQ_of hl.1 hl.2)

set_option linter.unusedSimpArgs false in
theorem step26 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (single r) (fun z => (rN cr).2.refs.count z) (T24 cq cr q r s 1)
      (T26 cq cr q r s) .idle (c25 r s) (c26 cr r s 9) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c25 r s) := by roles_tac
  have hl := look_pre [(r, rN cr)] (by simp [h3, h4])
  exact ⟨hR, .inl ⟨[], .retireZero, c25 r s, rfl, rfl, rfl, rfl, rfl, step26_alloc hp,
    fun blk hb _ => by
      simp [GcdCursor.rawBlocks, GcdPair.block, c25, cw, GcdCursor.start] at hb; subst hb
      exact ⟨(by show List.count (s, 24) [br cr r, bs s] = List.count (s, 24) [bs s]; simp [h9]),
        (by show List.count (s, 24) [br cr r, bs s] = List.count (s, 24) [bs s]; simp [h9]),
        (by show (s, 24) ∈ [br cr r, bs s] ↔ (s, 24) ∈ [bs s]; simp), fun _ _ _ => rfl⟩,
    r, rN cr, cr, [], rfl, lookup_self, rfl, none_l₀ h3 h4,
    (by rw [rN_extent]; exact List.mem_cons_self),
    keepsBut_of [xa, ya] (fun b hb hx => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c25, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢
      omega)
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact keeps_ofH (single_ne (Ne.symm h4)) (by rw [rN_refs]; rfl) ((lookX (.inl rfl)).trans hl.2.symm)
            (by rw [heldB_x, heldB_x]) (by rw [heldB_x, heldB_x]) fun _ _ _ _ _ => rfl
        · exact keeps_ofH (single_ne (Ne.symm h3)) (by rw [rN_refs]; rfl) ((lookY (.inl rfl)).trans hl.1.symm)
            (by rw [heldB_y, heldB_y]) (by rw [heldB_y, heldB_y]) fun _ _ _ _ _ => rfl),
    by rw [rN_extent]; rfl⟩⟩

/-- The zero's header words, before and after the link: count 1, then 0. -/
abbrev wZ : Nat := 1 + 2 ^ 48 + Layout.tagScalarArray * 2 ^ 56

omit hp in
theorem hdr_wZ : hdrBytes (hN 1) = leBytes 8 wZ := by decide
omit hp in
theorem hdr_wZ0 : hdrBytes (hN 0) = leBytes 8 (wZ / 2 ^ 48 * 2 ^ 48) := by decide

omit hp in
theorem enc_sarr (rc : Int) (cap : Nat) :
    Obj.encode (hN rc, ObjBody.sarray cap []) = hdrBytes (hN rc) ++ (leBytes 8 0 ++ (leBytes 8 cap ++ [])) := by
  simp [Obj.encode]

omit hp in
/-- Two encodings differing in their header word agree past it. -/
theorem agree_hdr {h h' : ObjHdr} {c : List UInt8} :
    ∀ i, (i < 0 ∨ 0 + 8 ≤ i) → (hdrBytes h' ++ c)[i]? = (hdrBytes h ++ c)[i]? := by
  intro i hi
  have : 8 ≤ i := by omega
  rw [List.getElem?_append_right (by rw [hdrBytes_length]; omega),
    List.getElem?_append_right (by rw [hdrBytes_length]; omega), hdrBytes_length, hdrBytes_length]

omit hp in
theorem w27 : WritesOnly (readerOf (img2 cq cr q r s)) (readerOf (img3 cq cr q r s)) (r + 0) 8 := by
  rw [show img2 cq cr q r s = imgQ (cq := cq) (q := q) ++ (r, rN cr) :: [(s, pairYR r)] from by
      simp [img2, imgQR],
    show img3 cq cr q r s = imgQ (cq := cq) (q := q) ++ (r, rZ cr) :: [(s, pairYR r)] from rfl]
  refine readerOf_swap _ _ r (rN cr) (rZ cr) 0 8 ?_ ?_
  · rw [rN, rZ, enc_sarr, enc_sarr]; simp [hdrBytes_length]
  · rw [rN, rZ, enc_sarr, enc_sarr]
    exact agree_hdr

theorem word27 : WordAt (readerOf (img2 cq cr q r s)) (r + 0) wZ := by
  have hl := img2_ok hp
  have h := readerOf_bytesAt (img2_nd hp) (fun r hr => (hl.1 r hr).2.1) hl.2.2 (q := (r, rN cr))
    (by simp [img2, imgQR])
  change BytesAt _ r (Obj.encode (hN 1, ObjBody.sarray cr [])) at h
  rw [enc_sarr, hdr_wZ] at h
  exact BytesAt.prefix h

omit hp in
theorem rZ_extent : (rZ cr).extent = 24 + cr := by
  simp [rZ, hN, Obj.extent, ObjHdr.elemSize, Layout.sarrayDataOff, Layout.linearMarkMask]

omit hp in
theorem rZ_wf : (rZ cr).WF := by
  unfold Obj.WF rZ hN
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [ObjBody.fields, ObjHdr.elemSize, Layout.linearMarkMask]

theorem word27' : WordAt (readerOf (img3 cq cr q r s)) (r + 0) (wZ / 2 ^ 48 * 2 ^ 48) := by
  have hl := img2_ok hp
  have hf : ∀ x ∈ img3 cq cr q r s, ∃ y ∈ img2 cq cr q r s, y.1 = x.1 ∧ y.2.extent = x.2.extent := by
    intro x hx
    simp only [img3, imgQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact ⟨x, by simp [img2, imgQR, imgQ, hx], rfl, rfl⟩
    · exact ⟨x, by simp [img2, imgQR, imgQ, hx], rfl, rfl⟩
    · subst hx; exact ⟨(r, rN cr), by simp [img2, imgQR], rfl, by rw [rN_extent, rZ_extent]⟩
    · exact ⟨x, by simp [img2, hx], rfl, rfl⟩
  have hnd : ((img3 cq cr q r s).map (·.1)).Nodup := by
    have := img2_nd hp
    simpa [img3, img2, imgQR, imgQ] using this
  have hwf : ∀ x ∈ img3 cq cr q r s, x.2.WF := by
    intro x hx
    simp only [img3, imgQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact (hl.1 x (by simp [img2, imgQR, imgQ, hx])).2.1
    · exact (hl.1 x (by simp [img2, imgQR, imgQ, hx])).2.1
    · subst hx; exact rZ_wf
    · exact (hl.1 x (by simp [img2, hx])).2.1
  have hdis : ∀ a ∈ img3 cq cr q r s, ∀ b ∈ img3 cq cr q r s, a.1 ≠ b.1 →
      a.1 + a.2.extent ≤ b.1 ∨ b.1 + b.2.extent ≤ a.1 := by
    intro a ha b hb hne
    obtain ⟨a', ha', ea, xa'⟩ := hf a ha
    obtain ⟨b', hb', eb, xb'⟩ := hf b hb
    have := hl.2.2 a' ha' b' hb' (by rw [ea, eb]; exact hne)
    rw [ea, eb, xa', xb'] at this; exact this
  have h := readerOf_bytesAt hnd hwf hdis (q := (r, rZ cr)) (by simp [img3])
  change BytesAt _ r (Obj.encode (hN 0, ObjBody.sarray cr [])) at h
  rw [enc_sarr, hdr_wZ0] at h
  exact BytesAt.prefix h

omit hp in
theorem step27_alloc : AllocStep A (fun _ => 0) (fun _ => 0) (T26 cq cr q r s).g (T27 cq cr q r s [br cr r, bs s]).g :=
  .init (p := r) (n := 24 + cr) (q := r + 0) (m := 8) List.mem_cons_self List.mem_cons_self
    (Nat.le_add_right _ _) (by omega) rfl w27 rfl rfl rfl rfl rfl rfl

omit hp in
theorem own27 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (T26 cq cr q r s) (T27 cq cr q r s [br cr r, bs s])
      .idle :=
  own_allocH W Ψ step27_alloc (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1)
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))

theorem step27 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (T26 cq cr q r s) (T27 cq cr q r s [br cr r, bs s])
      .idle (c26 cr r s 9) (c26 cr r s 10) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have := hp.ry; have := hp.rx; have := hp.rs
  have hR : GcdRoles gN (c26 cr r s 9) := by roles_tac
  exact ⟨hR, .inl ⟨[], .linkZero, c26 cr r s 9, rfl, rfl, rfl, rfl, rfl, step27_alloc,
    keepsBut_of [xa, ya] (fun b hb _ => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c26, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
      (fun b hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact keeps_ofH rfl rfl rfl rfl rfl fun o ho x _ hx => w27 x (by
            rw [lookX (.inl rfl)] at ho; cases ho; rw [xObj_extent] at hx; omega)
        · exact keeps_ofH rfl rfl rfl rfl rfl fun o ho x _ hx => w27 x (by
            rw [lookY (.inl rfl)] at ho; cases ho; rw [yObj_extent] at hx; omega)),
    r, 24 + cr, wZ, rfl, List.mem_cons_self, List.mem_cons_self,
    fun blk hb hx => by
      simp [GcdCursor.rawBlocks, GcdPair.block, c26, cw, GcdCursor.start] at hb hx
      rcases hb with rfl | rfl
      · exact ⟨rfl, rfl, Iff.rfl, fun x h1 h2 => w27 x (by omega)⟩
      · exact absurd rfl hx,
    rfl, w27, word27 hp, word27' hp, rfl, rfl, rfl, rfl⟩⟩

theorem erase28 : [br cr r, bs s].erase (s, 24) = [br cr r] := by
  rw [erase_ne (pne hp.ne.2.2.2.2.2.2.2.2), erase_self]

theorem step28_alloc :
    AllocStep A (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r, bs s]).g (T27 cq cr q r s [br cr r]).g :=
  .free (p := s) (n := 24) (.inl (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [show (T27 cq cr q r s [br cr r, bs s]).g.V.pending = [br cr r, bs s] from rfl, erase28 hp]; rfl)
    (fun _ _ => rfl) rfl rfl rfl rfl (erase28 hp).symm rfl

theorem own28 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r, bs s])
      (T27 cq cr q r s [br cr r]) .idle :=
  own_allocH W Ψ (step28_alloc hp) (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1)
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))

set_option linter.unusedSimpArgs false in
theorem step28 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r, bs s])
      (T27 cq cr q r s [br cr r]) .idle (c26 cr r s 10) (c28 cr r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c26 cr r s 10) := by roles_tac
  exact ⟨hR, .inl ⟨[], .freeFinal, c26 cr r s 10, rfl, rfl, rfl, rfl, rfl, step28_alloc hp,
    fun _ => rfl, fun _ => rfl, rfl,
    keepsBut_of [xa, ya] (fun b hb _ => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c26, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
      (fun _ _ => keeps_ofH rfl rfl rfl rfl rfl fun _ _ _ _ _ => rfl),
    s, 24, rfl,
    fun blk hb hx => by
      simp [GcdCursor.rawBlocks, GcdPair.block, c26, cw, GcdCursor.start] at hb hx
      rcases hb with rfl | rfl
      · exact absurd rfl hx
      · exact ⟨(by
            show List.count (r, 24 + cr) [br cr r] = List.count (r, 24 + cr) [br cr r, bs s]
            simp [List.count_cons, h9, Ne.symm h9]),
          (by
            show List.count (r, 24 + cr) [br cr r] = List.count (r, 24 + cr) [br cr r, bs s]
            simp [List.count_cons, h9, Ne.symm h9]),
          (by show (r, 24 + cr) ∈ [br cr r] ↔ (r, 24 + cr) ∈ [br cr r, bs s]; simp), fun _ _ _ => rfl⟩,
    (erase28 hp).symm,
    (by rw [show (T27 cq cr q r s [br cr r, bs s]).g.V.pending = [br cr r, bs s] from rfl, erase28 hp]; rfl),
    rfl⟩⟩

omit hp in
theorem step29_alloc :
    AllocStep A (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r]).g (T27 cq cr q r s []).g :=
  .free (p := r) (n := 24 + cr) (.inl List.mem_cons_self) List.mem_cons_self
    (by rw [show (T27 cq cr q r s [br cr r]).g.V.pending = [br cr r] from rfl, erase_self]; rfl)
    (fun _ _ => rfl) rfl rfl rfl rfl (by show [] = [br cr r].erase (r, 24 + cr); rw [erase_self]) rfl

omit hp in
theorem own29 (W : List Nat) (Ψ : RetPolicy) :
    OwnE_R A Ψ Q Q 0 hf W .idle (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r])
      (T27 cq cr q r s []) .idle :=
  own_allocH W Ψ step29_alloc (fun _ => Nat.zero_le _) rfl (fun _ _ h0 h1 => nomatch h0.symm.trans h1)
    (stQ_of (lookY (.inl rfl)) (lookX (.inl rfl)))

theorem step29 (W : List Nat) :
    GcdStep A Q 0 hf gN W .idle (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r])
      (T27 cq cr q r s []) .idle (c28 cr r) c29 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp.ne
  obtain ⟨m1, m2, m3⟩ := hp.m8
  have e1 : ya = 64 := rfl; have e2 : xa = 4096 := rfl
  have hR : GcdRoles gN (c28 cr r) := by roles_tac
  exact ⟨hR, .inl ⟨[], .freeZero, c28 cr r, rfl, rfl, rfl, rfl, rfl, step29_alloc,
    fun _ => rfl, fun _ => rfl, rfl,
    keepsBut_of [xa, ya] (fun b hb _ => by
      simp [GcdCursor.liveAddrs, GcdPair.liveAddrs, heapOps_gN, c28, cw, GcdCursor.start] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
      (fun _ _ => keeps_ofH rfl rfl rfl rfl rfl fun _ _ _ _ _ => rfl),
    rfl, r, 24 + cr, rfl,
    rawKept_of (fun b hb => by simpa [GcdCursor.rawBlocks, GcdPair.block, c28, cw, GcdCursor.start] using hb),
    (by show [] = [br cr r].erase (r, 24 + cr); rw [erase_self]),
    (by rw [show (T27 cq cr q r s [br cr r]).g.V.pending = [br cr r] from rfl, erase_self]; rfl),
    rfl⟩⟩

end Tail

/-! ## The edges, as the trace's -/

section Spine

abbrev Own (Ψ : RetPolicy) := GcdOwnE A Ψ Q Q 0 hf gN
abbrev Env := GcdEnvE 0

variable (Ψ : RetPolicy) (W : List Nat) (f : GcdFin)

theorem e1 : Own Ψ W (.idle, c0 f) (fun _ => 0) (single xa) (sN 0 0) (sN 0 1) (.idle, c1 f) :=
  ⟨own1 W Ψ, step1 f W⟩
theorem e2 : Own Ψ W (.idle, c1 f) (fun _ => 0) (single ya) (sN 0 1) (sN 1 1) (.idle, c2 f) :=
  ⟨own2 W Ψ, step2 f W⟩
theorem e3 : Own Ψ W (.idle, c2 f) (fun q => pairXY.2.refs.count q) (single pa) (sN 1 1) S3 (.idle, c3 f) :=
  ⟨own3 W Ψ, step3 f W⟩
theorem e4 : Own Ψ W (.idle, c3 f) (single pa) (fun q => pairXY.2.refs.count q) S3 S4 (.idle, c4 f) :=
  ⟨own4 W Ψ, step4 f W⟩
theorem e5 : Own Ψ W (.idle, c4 f) (fun _ => 0) (fun _ => 0) S4 S5 (.idle, cd f 5) :=
  ⟨own5 W Ψ, step5 f W⟩
theorem eInc (k m : Nat) (hk : k = 5 ∨ k = 6 ∨ k = 7) :
    Own Ψ W (.idle, cd f k) (fun _ => 0) (single ya) (Sd m 1) (Sd (m + 1) 1) (.idle, cd f (k + 1)) :=
  ⟨ownIncY m 1 W Ψ, stepIncY f k m hk W⟩
theorem eDec (k m : Nat) (hk : k = 8 ∨ k = 9) :
    Own Ψ W (.idle, cd f k) (single ya) (fun _ => 0) (Sd (m + 1) 1) (Sd m 1) (.idle, cd f (k + 1)) :=
  ⟨ownDecY m 1 W Ψ, stepDecY f k m hk W⟩
theorem e11 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, cd f 10) (single (if f = .up then xa else ya)) (fun _ => 0) (Sd 2 1) (S11 f)
      (.idle, c11 f) := by
  rcases hf' with rfl | rfl
  · exact ⟨ownDecY 1 1 W Ψ, step11 .down (.inl rfl) W⟩
  · exact ⟨ownDecX 2 0 W Ψ, step11 .up (.inr rfl) W⟩
theorem e12 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c11 f) (single (if f = .up then ya else xa)) (fun _ => 0) (S11 f) (Sd 1 0)
      (.idle, c12) := by
  rw [← cy_eq f]
  rcases hf' with rfl | rfl
  · exact ⟨ownDecX 1 0 W Ψ, step12 .down (.inl rfl) W⟩
  · exact ⟨ownDecY 1 0 W Ψ, step12 .up (.inr rfl) W⟩

variable {cq cr q r s : Nat} (hp : Place A cq cr q r s)
include hp

theorem e13 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c12) (fun _ => 0) (fun _ => 0) (Sd 1 0) (T13 cq q) (.idle, c12) := by
  rw [← cy_eq f]; exact ⟨own13 hp W Ψ, priv13 hp f hf' W⟩
theorem e14 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c12) (fun _ => 0) (fun _ => 0) (T13 cq q) (T14 cq cr q r) (.idle, c12) := by
  rw [← cy_eq f]; exact ⟨own14 hp W Ψ, priv14 hp f hf' W⟩
theorem e15 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c12) (fun _ => 0) (fun _ => 0) (T14 cq cr q r) (T15 cq cr q r s) (.idle, c12) := by
  rw [← cy_eq f]; exact ⟨own15 hp W Ψ, priv15 hp f hf' W⟩
theorem e16 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c12) (fun z => (qN cq).2.refs.count z) (single q) (T15 cq cr q r s) (T16 cq cr q r s)
      (.idle, c12) := by
  rw [← cy_eq f]; exact ⟨own16 hp W Ψ, priv16 hp f hf' W⟩
theorem e17 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c12) (fun z => (rN cr).2.refs.count z) (single r) (T16 cq cr q r s) (T17 cq cr q r s)
      (.idle, c12) := by
  rw [← cy_eq f]; exact ⟨own17 hp W Ψ, priv17 hp f hf' W⟩
theorem e18 (hf' : f = .down ∨ f = .up) :
    Own Ψ W (.idle, c12) (fun z => (resN q r).2.refs.count z) (single s) (T17 cq cr q r s)
      (T18 cq cr q r s) (.idle, c12) := by
  rw [← cy_eq f]; exact ⟨own18 hp W Ψ, priv18 hp f hf' W⟩

theorem e19 : Own Ψ W (.idle, c12) (single s) (fun z => (resN q r).2.refs.count z) (T18 cq cr q r s)
    (T19 cq cr q r s) (.idle, c19 q r s) := ⟨own19 hp W Ψ, step19 hp W⟩
theorem e20 : Own Ψ W (.idle, c19 q r s) (single q) (fun _ => 0) (T19 cq cr q r s) (T20 cq cr q r s)
    (.idle, c20 r s 3) := ⟨own20 hp W Ψ, step20 hp W⟩
theorem e21 : Own Ψ W (.idle, c20 r s 3) (fun _ => 0) (fun _ => 0) (T20 cq cr q r s) (T21 cq cr q r s)
    (.idle, c20 r s 4) := ⟨own21 hp W Ψ, step21 hp W⟩
theorem e22 : Own Ψ W (.idle, c20 r s 4) (fun z => (pairYR r).2.refs.count z) (single s) (T21 cq cr q r s)
    (T22 cq cr q r s 0) (.idle, c22 r s) := ⟨own22 hp W Ψ, step22 hp W⟩
theorem e23 : Own Ψ W (.idle, c22 r s) (fun _ => 0) (single ya) (T22 cq cr q r s 0) (T22 cq cr q r s 1)
    (.idle, c23 r s) := ⟨own23 hp W Ψ, step23 hp W⟩
theorem e24 : Own Ψ W (.idle, c23 r s) (single s) (fun z => (pairYR r).2.refs.count z) (T22 cq cr q r s 1)
    (T24 cq cr q r s 2) (.idle, c24 r s) := ⟨own24 hp W Ψ, step24 hp W⟩
theorem e25 : Own Ψ W (.idle, c24 r s) (single ya) (fun _ => 0) (T24 cq cr q r s 2) (T24 cq cr q r s 1)
    (.idle, c25 r s) := ⟨own25 hp W Ψ, step25 hp W⟩
theorem e26 : Own Ψ W (.idle, c25 r s) (single r) (fun z => (rN cr).2.refs.count z) (T24 cq cr q r s 1)
    (T26 cq cr q r s) (.idle, c26 cr r s 9) := ⟨own26 hp W Ψ, step26 hp W⟩
theorem e27 : Own Ψ W (.idle, c26 cr r s 9) (fun _ => 0) (fun _ => 0) (T26 cq cr q r s)
    (T27 cq cr q r s [br cr r, bs s]) (.idle, c26 cr r s 10) := ⟨own27 W Ψ, step27 hp W⟩
theorem e28 : Own Ψ W (.idle, c26 cr r s 10) (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r, bs s])
    (T27 cq cr q r s [br cr r]) (.idle, c28 cr r) := ⟨own28 hp W Ψ, step28 hp W⟩
theorem e29 : Own Ψ W (.idle, c28 cr r) (fun _ => 0) (fun _ => 0) (T27 cq cr q r s [br cr r])
    (T27 cq cr q r s []) (.idle, c29) := ⟨own29 W Ψ, step29 hp W⟩

end Spine

/-! ## The trace

Four pieces, cut at the state's adoption (3), at `recip`'s retain (8)
and at the new state's adoption (22). -/

def trA : List RunStep :=
  [⟨true, fun _ => 0, single xa, sN 0 1⟩, ⟨true, fun _ => 0, single ya, sN 1 1⟩,
    ⟨true, fun q => pairXY.2.refs.count q, single pa, S3⟩]

def trB : List RunStep :=
  [⟨true, single pa, fun q => pairXY.2.refs.count q, S4⟩, ⟨true, fun _ => 0, fun _ => 0, S5⟩,
    ⟨true, fun _ => 0, single ya, Sd 2 1⟩, ⟨true, fun _ => 0, single ya, Sd 3 1⟩,
    ⟨true, fun _ => 0, single ya, Sd 4 1⟩]

def trC (f : GcdFin) (cq cr q r s : Nat) : List RunStep :=
  [⟨true, single ya, fun _ => 0, Sd 3 1⟩, ⟨true, single ya, fun _ => 0, Sd 2 1⟩,
    ⟨true, single (if f = .up then xa else ya), fun _ => 0, S11 f⟩,
    ⟨true, single (if f = .up then ya else xa), fun _ => 0, Sd 1 0⟩,
    ⟨true, fun _ => 0, fun _ => 0, T13 cq q⟩, ⟨true, fun _ => 0, fun _ => 0, T14 cq cr q r⟩,
    ⟨true, fun _ => 0, fun _ => 0, T15 cq cr q r s⟩,
    ⟨true, fun z => (qN cq).2.refs.count z, single q, T16 cq cr q r s⟩,
    ⟨true, fun z => (rN cr).2.refs.count z, single r, T17 cq cr q r s⟩,
    ⟨true, fun z => (resN q r).2.refs.count z, single s, T18 cq cr q r s⟩,
    ⟨true, single s, fun z => (resN q r).2.refs.count z, T19 cq cr q r s⟩,
    ⟨true, single q, fun _ => 0, T20 cq cr q r s⟩, ⟨true, fun _ => 0, fun _ => 0, T21 cq cr q r s⟩,
    ⟨true, fun z => (pairYR r).2.refs.count z, single s, T22 cq cr q r s 0⟩]

def trD (cq cr q r s : Nat) : List RunStep :=
  [⟨true, fun _ => 0, single ya, T22 cq cr q r s 1⟩,
    ⟨true, single s, fun z => (pairYR r).2.refs.count z, T24 cq cr q r s 2⟩,
    ⟨true, single ya, fun _ => 0, T24 cq cr q r s 1⟩,
    ⟨true, single r, fun z => (rN cr).2.refs.count z, T26 cq cr q r s⟩,
    ⟨true, fun _ => 0, fun _ => 0, T27 cq cr q r s [br cr r, bs s]⟩,
    ⟨true, fun _ => 0, fun _ => 0, T27 cq cr q r s [br cr r]⟩,
    ⟨true, fun _ => 0, fun _ => 0, T27 cq cr q r s []⟩]

def tr (f : GcdFin) (cq cr q r s : Nat) : List RunStep := trA ++ trB ++ trC f cq cr q r s ++ trD cq cr q r s

theorem tr_length (f : GcdFin) (cq cr q r s : Nat) : (tr f cq cr q r s).length = 29 := rfl

theorem S11_pend (f : GcdFin) : (S11 f).g.pend = [] := by cases f <;> rfl

section Runs

variable (Ψ : RetPolicy) (f : GcdFin)

theorem spineA :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0 f) s₀ trA
      (.idle, c3 f) :=
  .own (e1 Ψ _ f) (gC rfl) (gW rfl) (gS rfl) <| .own (e2 Ψ _ f) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e3 Ψ _ f) (gC rfl) (gW rfl) (gS rfl) <| .done _ _ _

theorem spineB (W : List Nat) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf W (.idle, c3 f) S3 trB
      (.idle, cd f 8) :=
  .own (e4 Ψ _ f) (gC rfl) (gW rfl) (gS rfl) <| .own (e5 Ψ _ f) (gC rfl) (gW rfl) (gS rfl) <|
  .own (eInc Ψ _ f 5 1 (.inl rfl)) (gC rfl) (gW rfl) (gS rfl) <|
  .own (eInc Ψ _ f 6 2 (.inr (.inl rfl))) (gC rfl) (gW rfl) (gS rfl) <|
  .own (eInc Ψ _ f 7 3 (.inr (.inr rfl))) (gC rfl) (gW rfl) (gS rfl) <| .done _ _ _

variable {cq cr q r s : Nat} (hp : Place A cq cr q r s)
include hp

theorem spineC (hf' : f = .down ∨ f = .up) (W : List Nat) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf W (.idle, cd f 8) (Sd 4 1)
      (trC f cq cr q r s) (.idle, c22 r s) :=
  .own (eDec Ψ _ f 8 3 (.inl rfl)) (gC rfl) (gW rfl) (gS rfl) <|
  .own (eDec Ψ _ f 9 2 (.inr rfl)) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e11 Ψ _ f hf') (gC rfl) (gW rfl) (gS rfl) <| .own (e12 Ψ _ f hf') (gC (S11_pend f)) (gW (S11_pend f)) (gS (S11_pend f)) <|
  .own (e13 Ψ _ f hp hf') (gC rfl) (gW rfl) (gS rfl) <| .own (e14 Ψ _ f hp hf') (gC rfl) (gW rfl) (gS rfl) <|
  .own (e15 Ψ _ f hp hf') (gC rfl) (gW rfl) (gS rfl) <| .own (e16 Ψ _ f hp hf') (gC rfl) (gW rfl) (gS rfl) <|
  .own (e17 Ψ _ f hp hf') (gC rfl) (gW rfl) (gS rfl) <| .own (e18 Ψ _ f hp hf') (gC rfl) (gW rfl) (gS rfl) <|
  .own (e19 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <| .own (e20 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e21 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <| .own (e22 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <|
  .done _ _ _

omit f in
theorem spineD (W : List Nat) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf W (.idle, c22 r s)
      (T22 cq cr q r s 0) (trD cq cr q r s) (.idle, c29) :=
  .own (e23 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <| .own (e24 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e25 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <| .own (e26 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e27 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <| .own (e28 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <|
  .own (e29 Ψ _ hp) (gC rfl) (gW rfl) (gS rfl) <| .done _ _ _

omit hp in
theorem spineAB :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0 f) s₀
      (trA ++ trB) (.idle, cd f 8) :=
  GRunS.SeqOn.append_iff.mpr ⟨_, spineA Ψ f, spineB Ψ f _⟩

theorem spineABC (hf' : f = .down ∨ f = .up) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, c0 f) s₀
      (trA ++ trB ++ trC f cq cr q r s) (.idle, c22 r s) :=
  GRunS.SeqOn.append_iff.mpr ⟨_, spineAB Ψ f, spineC Ψ f hp hf' _⟩

/-- **The whole run's spine**, from the word's start to the final cursor. -/
theorem spine (hf' : f = .down ∨ f = .up) :
    GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf [] (.idle, GcdCursor.start (word f))
      s₀ (tr f cq cr q r s) (.idle, GcdCursor.final (some ya)) :=
  c29_final ▸ GRunS.SeqOn.append_iff.mpr ⟨_, spineABC Ψ f hp hf', spineD Ψ hp _⟩

omit hp in
/-- **The result**: `y`, the `Nat` `gcd x y`, reserved. -/
theorem ret : GcdReturn gN s₀ (tr f cq cr q r s) (some ya) ya := by
  have hg : Nat.gcd gN.xa gN.xb = yV := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero x_mod_y)
  refine ⟨?_, ?_⟩
  · rw [hg]; exact isNat_y
  · rw [hg]; simp only [not_small_y, ↓reduceIte]

end Runs


/-! ## The trace at the run's finish

`fin` is the estimate's branch, `.down` or `.up` (`label`); nothing below
evaluates it. -/

abbrev fin : GcdFin := gcdFinOf xV yV

theorem target : gN.target = some ya := by simp [GcdArgs.target, gN, not_small_y]

/-- **The gcd call's full trace on the Newton path**, at `gcd (2 ^ 49151)
(2 ^ 24575)`: entry, word, spine and result, at any scratch capacities
and addresses meeting `Place`. The grammar derives neither. `Place` is
the layout predicate for this trace's operands, at `0x40` and `0x1000`; a
real run's allocations meet the analogous conditions at its own
allocator's addresses, relative to its own operands (here the scratch
objects are supplied by six private edges, not an allocator replay).
`Place.exists` gives one admissible layout (`ScratchFits`, that layout's
condition only). The
profile is `aarch64_va48`, which `GcdWitness`'s helpers fix; `Place` is
stated at any profile, and `Place.exists` holds at any profile under its
capacity and `ScratchFits` premises. -/
theorem trace {cq cr q r s : Nat} (hp : Place A cq cr q r s) (Ψ : RetPolicy) :
    GcdTraceOn A Ψ Q Q 0 hf gN ya s₀ (tr fin cq cr q r s) [fin] (word fin) :=
  ⟨entry₀, expands rfl label, some ya, spine Ψ fin hp label, ret fin⟩

/-- **A trace exists at every capacity** the fixed layout fits: the
quotient's at least its 385 limbs, both sizes within `mallocMax`, and
`ScratchFits`. -/
theorem trace_inst (Ψ : RetPolicy) {cq cr : Nat} (hcap : 3080 ≤ cq)
    (mq : 24 + cq ≤ mallocMax) (mr : 24 + cr ≤ mallocMax) (hfit : ScratchFits A cq cr) :
    ∃ q r s, Place A cq cr q r s ∧
      GcdTraceOn A Ψ Q Q 0 hf gN ya s₀ (tr fin cq cr q r s) [fin] (word fin) :=
  ⟨_, _, _, Place.exists hcap mq mr hfit, trace (Place.exists hcap mq mr hfit) Ψ⟩

/-- The trace at the smallest quotient capacity, `3080` (its 385 limbs),
and an empty remainder. -/
theorem trace_3080 (Ψ : RetPolicy) :
    GcdTraceOn A Ψ Q Q 0 hf gN ya s₀ (tr fin 3080 0 0x2818 (rFix 3080) 8) [fin] (word fin) :=
  trace (Place.exists (by decide) (by decide) (by decide)
    (by unfold ScratchFits rFix align8; decide)) Ψ

/-! ## The theorems on it -/

section Theorems

variable {cq cr q r s : Nat} (hp : Place A cq cr q r s) (Ψ : RetPolicy)
include hp

omit hp in
theorem mine₀ : s₀.mine ya = 0 := by show heldB [(ya, 0), (xa, 0)] [] ya = 0; exact heldB_y

omit hp in
theorem mine₈ : (Sd 4 1).mine ya = 4 := by show heldB [(ya, 4), (xa, 1)] [] ya = 4; exact heldB_y

/-- **`GcdTraceOn.embed_disc`**: the run embeds, at the reservation. -/
theorem embed :
    ∃ ro log, GcdEmbedded A Ψ Q 0 hf gN ya s₀ (tr fin cq cr q r s) (word fin) ro log ∧
      GcdReturn gN s₀ (tr fin cq cr q r s) ro ya :=
  (trace hp Ψ).embed_disc disc target (.inl rfl) mine₀

/-- **`GcdTraceOn.holders_charged`**: the provenance at every cut. -/
theorem charged :
    ∃ ro log, GcdEmbedded A Ψ Q 0 hf gN ya s₀ (tr fin cq cr q r s) (word fin) ro log ∧
      GcdReturn gN s₀ (tr fin cq cr q r s) ro ya ∧
      GcdCharged gN ya [] (.idle, GcdCursor.start (word fin), []) s₀ ∧
      GcdChargedCuts A Ψ Q 0 hf gN ya s₀ (tr fin cq cr q r s) (word fin) ro log :=
  (trace hp Ψ).holders_charged disc target (.inl rfl) mine₀

omit hp in
/-- The charged spine carries the provenance to its end. -/
theorem charged_end {W : List Nat} {x xₑ : PhaseR × GcdCursor × List TempEv} {s : RunState}
    {tr : List RunStep}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor × List TempEv) (GcdChargedOwnE A Ψ Q 0 hf gN ya)
      (GcdChargedEnvE 0 gN ya) Q (fun _ => False) 0 hf W x s tr xₑ)
    (hc : GcdCharged gN ya W x s) :
    GcdCharged gN ya (GRunS.endW W s tr) xₑ (RunStep.last s tr) := by
  induction h with
  | done => exact hc
  | own step _ _ _ _ ih => exact ih step.2.2.2
  | env _ frame _ ih => exact ih frame.2.2.2

omit hp in
/-- The provenance at the end of a supplied spine from `s₀` and the
word's start. -/
theorem charged_at {trP : List RunStep} {c : GcdCursor}
    (h : GRunS.SeqOn A Ψ (PhaseR × GcdCursor) (Own Ψ) Env Q (fun _ => False) 0 hf []
      (.idle, c0 fin) s₀ trP (.idle, c)) :
    ∃ log, GcdCharged gN ya (GRunS.endW [] s₀ trP) (.idle, c, log) (RunStep.last s₀ trP) := by
  obtain ⟨hI₀, hT₀⟩ :=
    GcdInvCore.start (Q := Q) (hf := hf) entry₀ (expands rfl label) disc target mine₀
  have hG₀ :
      TempRunOn.Good Q (fun _ => False) hf ya scalarInv [] s₀ (gcdT gN ya (c0 fin) s₀) [] := by
    rw [show c0 fin = GcdCursor.start (word fin) from rfl, hT₀]
    exact TempRunOn.Good.start disc ((scalarFill_ok (A := A) (Ψ := Ψ) (Q₀ := Q) (tid := 0)
      (Φ := PhaseR) (relOf := relOfR)).init disc)
  obtain ⟨log, hc, -⟩ := GcdChargedCuts.of_inv (Q := Q) (hf := hf) entry₀ target (.inl rfl)
    h [] hI₀ hG₀
  exact ⟨[] ++ log, charged_end Ψ hc (GcdCharged.of_good hI₀ hG₀)⟩

omit hp in
/-- **Non-vacuity at the state's adoption (3)**: the state pair `[x, y]`
is a tracked holder of `y`, and `GcdCharged.holder_pos` charges its slot. -/
theorem holder₃ (Ψ : RetPolicy) :
    gcdHolders ya (c3 fin) = [pa] ∧ ∃ log, GcdCharged gN ya [] (.idle, c3 fin, log) S3 ∧
      ((if xa = ya then 1 else 0) + (if ya = ya then 1 else 0) : Int) ≤
        tempExcess (log.map TempEv.kind) := by
  refine ⟨rfl, ?_⟩
  obtain ⟨log, he⟩ := charged_at Ψ (spineA Ψ fin)
  have hW : GRunS.endW [] s₀ trA = [] := he.1
  rw [hW] at he
  exact ⟨log, he, he.holder_pos (GcdEntry.target_not_scalar entry₀ target) rfl (.inr rfl)
    (h := hP) rfl⟩

omit hp in
/-- **Non-vacuity inside the division, at `recip`'s retain (8)**: no live
pair exists there (the cursor's state and result slots are empty), so `y`
has no tracked holder; besides the caller's own reference (`hf`), the
call holds it four times (its binding as `Y` and three retains: the
loop's, Newton's and `recip`'s), and the charged count is exactly `4`. -/
theorem charged₈ (Ψ : RetPolicy) :
    (cd fin 8).st = none ∧ (cd fin 8).res = none ∧
      gcdHolders ya (cd fin 8) = [] ∧ (Sd 4 1).mine ya = 4 ∧
      ∃ log, GcdCharged gN ya [] (.idle, cd fin 8, log) (Sd 4 1) ∧
        tempExcess (log.map TempEv.kind) = 4 := by
  refine ⟨rfl, rfl, rfl, mine₈, ?_⟩
  obtain ⟨log, he⟩ := charged_at Ψ (spineAB Ψ fin)
  have hW : GRunS.endW [] s₀ (trA ++ trB) = [] := he.1
  rw [hW] at he
  refine ⟨log, he, ?_⟩
  have h2 := he.2.1
  have hs : ¬ gcdSpare ya (cd fin 8) := fun h => nomatch h.1
  rw [show gcdHolders ya (cd fin 8) = [] from rfl] at h2
  simp [gcdT, hs, edgesFrom] at h2
  rw [show (RunStep.last s₀ (trA ++ trB)).mine ya = 4 from mine₈] at h2
  omega

omit hp in
/-- **The count is not vacuous**: at the same cut and state, a log one
retain short (excess `3`) is not charged. -/
theorem charged₈_short (log : List TempEv) (h : tempExcess (log.map TempEv.kind) = 3) :
    ¬ GcdCharged gN ya [] (.idle, cd fin 8, log) (Sd 4 1) := by
  intro he
  have h2 := he.2.1
  have hs : ¬ gcdSpare ya (cd fin 8) := fun h => nomatch h.1
  rw [show gcdHolders ya (cd fin 8) = [] from rfl, h] at h2
  simp [gcdT, hs, edgesFrom] at h2
  rw [mine₈] at h2
  omega

/-- **Non-vacuity past the division, at the new state's adoption (22)**:
the new state `[y, 0]` is a tracked holder, and `GcdCharged.holder_pos`
charges its slot 0. -/
theorem holder₂₂ (Ψ : RetPolicy) :
    gcdHolders ya (c22 r s) = [s] ∧
      ∃ log, GcdCharged gN ya [] (.idle, c22 r s, log) (T22 cq cr q r s 0) ∧
        ((if ya = ya then 1 else 0) + (if r = ya then 1 else 0) : Int) ≤
          tempExcess (log.map TempEv.kind) := by
  refine ⟨by simp [gcdHolders, c22, cw, GcdCursor.start], ?_⟩
  obtain ⟨log, he⟩ := charged_at Ψ (spineABC Ψ fin hp label)
  have hW : GRunS.endW [] s₀ (trA ++ trB ++ trC fin cq cr q r s) = [] := he.1
  rw [hW] at he
  exact ⟨log, he, he.holder_pos (GcdEntry.target_not_scalar entry₀ target) rfl (.inl rfl)
    (h := hP) lookup_self⟩

omit hp in
/-- The cuts are the trace's: its first 3, 8 and 22 steps. -/
theorem cuts : (tr fin cq cr q r s).take 3 = trA ∧
    (tr fin cq cr q r s).take 8 = trA ++ trB ∧
    (tr fin cq cr q r s).take 22 = trA ++ trB ++ trC fin cq cr q r s := ⟨rfl, rfl, rfl⟩

end Theorems

end LeanObjectModelTests.GcdNewtonWitness
