/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyInv
public import LeanObjectModel.CallGlobal
public import LeanObjectModel.CallLaid

/-!
# Application and forcing over the global invariant (milestone 5)

`lean_apply_n` (`ApplyAux`, `Apply`) and the forcing of a thunk
(`ThunkForce`, `ThunkGetAny`, `ThunkGetOwn`) as steps over the global
invariant, sequentially, next to their sequential forms
(`ApplyAux.entryOK` and the others, `ApplyInv.lean`).

The entry is the invariant with the closure's and the arguments'
references among the threads' and the skips earlier operations recorded
at untracked counts, the counts in range (`CallGlobal`), the ledger
premise `CallReads`, for read roots `R` that include the callees'
declared globals and are referred to from outside, and a base `B` of
the references outside the call (`B ≤ ext`, what keeps an object
`Kept`), and the
layout and storage of what the call reads (`CallState.ReadsLaid`,
`CallLaid.lean`: every object at a tracked count the call reads
allocator-backed and packable, as `EntryOK.storage` has it, so that no
drop or free of the call reaches storage the allocator did not hand out).
No sequential entry (`EntryOK`) is asked: no count need be exact, an
object may have more physical edges than its count (`stale` ones, which
the ledger records), and an object the call does not read need not be
encoded. The callees are legal at the layout of their entry
(`CodeSpecs.LegalLaid`), which a sequential entry gives too
(`CodeSpecs.LegalLaid.legal`). `fix_args`'s fresh closure is
packable when the environment's fresh blocks are (`RuntimeEnv.Packable`,
as for the sequential forms). The premise gives each operation's own
ledger condition where it runs. The ends are the same on the result:
every arm keeps them (with `KeepsBodies` and `KeepsStorage`), `fix_args` (`FixArgs.callGlobal`), the release of
a saturated call's closure (`ReleaseClosure.callGlobal`), each of
`OverCall`'s and `OverReturn`'s arms (`OverCall.callGlobal_events`), a tagged
scalar's `DecEach` (`DecEach.callGlobal`), and the code's run between
them (`CodeCall.globalInv_events`, from `LegalRun.callGlobal_reads` and
`LegalRun.readsLaid`, with the tokens the application keeps over the
call among the roots and the references outside the call). Forcing a
thunk the caller keeps among the roots passes the closure's reference
from the thunk to the application and the result's back
(`GlobalInv.setBody_thunk`), when clearing its slot keeps kept the
kept target of each entry without a source at a tracked count
(`ThunkKeptOff`): what the slot's edge alone kept becomes the call's to
drop. Other objects, those only `stale` entries or no entry are about,
may lose their witness.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## Increments of untracked counts -/

/-- Increments keep an untracked raw count untracked and raw. -/
theorem incIter_raw_untracked {rc : Int} (hr : RcRange rc) (hu : (rcKind rc).logical = none)
    (hraw : (rawCount rc).isSome) :
    ∀ k, (rawCount (incIter rc k)).isSome ∧ (rcKind (incIter rc k)).logical = none
  | 0 => ⟨hraw, hu⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := incIter_raw_untracked hr hu hraw k
    have hrk := (incIter_countStep hr k).2
    exact ⟨rawCount_incRefN_untracked hrk h2 h1 1, incRefN_untracked hrk h2 1⟩

/-- Increments that skip leave the count untracked and raw: the
skipping one does (`incSkipped` asks for a raw count after it), and the
later ones keep it so. -/
theorem incEachSkipped_pos {rc : Int} (hr : RcRange rc) {k : Nat} (h : 0 < incEachSkipped rc k) :
    (rawCount (incIter rc k)).isSome ∧ (rcKind (incIter rc k)).logical = none := by
  refine ⟨?_, logical_none_iff.mpr (.inr (incIter_le_stickyDrop hr h))⟩
  induction k with
  | zero => simp [incEachSkipped] at h
  | succ k ih =>
    simp only [incEachSkipped] at h
    have hrk := (incIter_countStep hr k).2
    by_cases h' : 0 < incEachSkipped rc k
    · exact rawCount_incRefN_untracked hrk
        (logical_none_iff.mpr (.inr (incIter_le_stickyDrop hr h'))) (ih h') 1
    · have hs : 0 < incSkipped (incIter rc k) 1 := by omega
      show (rawCount (incRefN (incIter rc k) 1)).isSome
      cases e : rawCount (incRefN (incIter rc k) 1) with
      | some _ => rfl
      | none =>
        exfalso
        unfold incSkipped at hs
        rw [e] at hs
        split at hs <;> simp_all

/-- Skips at untracked counts stay so under increments. -/
theorem UntrackedSkips.incEach {H : LeanHeap} {K : List InFlight} (h : UntrackedSkips H K)
    (hr : ∀ c o, H c = some o → RcRange o.1.rc) (ws : List Nat) :
    UntrackedSkips (H.incEach ws) K :=
  h.mono fun c o hc hu hraw => by
    obtain ⟨h1, h2⟩ := incIter_raw_untracked (hr c o hc) hu hraw (ws.count c)
    exact ⟨({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2), by simp [LeanHeap.incEach, hc],
      h2, h1⟩

/-- The skips of `IncEach` are at untracked counts after it. -/
theorem IncEachSkips.untracked {H : LeanHeap} {ws : List Nat} {L₃ : List InFlight}
    (h : IncEachSkips H ws L₃) (hr : ∀ c o, H c = some o → RcRange o.1.rc) :
    UntrackedSkips (H.incEach ws) L₃ := fun x hx => by
  obtain ⟨c, rfl⟩ := h.1 x hx
  have hpos := List.count_pos_iff.mpr hx
  rw [h.2 c] at hpos
  cases hc : H c with
  | none => rw [hc] at hpos; simp at hpos
  | some o =>
    rw [hc] at hpos; simp only [Option.map_some, Option.getD_some] at hpos
    obtain ⟨h1, h2⟩ := incEachSkipped_pos (hr c o hc) hpos
    exact ⟨⟨c, .inl rfl⟩, ({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2),
      by simp [LeanHeap.incEach, hc, InFlight.target], h2, h1⟩

/-! ## What the arms keep of the heap -/

/-- Every object of `H'` is one of `H`'s, with its body, and every
object of `H` at an untracked count is at one in `H'`: what the
closure arms but `fix_args`'s fresh object do to the heap. -/
def KeepsBodies (H H' : LeanHeap) : Prop :=
  (∀ b ob', H' b = some ob' → ∃ ob, H b = some ob ∧ ob'.2 = ob.2) ∧
  ∀ c o, H c = some o → (rcKind o.1.rc).logical = none →
    ∃ o', H' c = some o' ∧ (rcKind o'.1.rc).logical = none

theorem KeepsBodies.refl (H : LeanHeap) : KeepsBodies H H :=
  ⟨fun _ ob h => ⟨ob, h, rfl⟩, fun _ o h hu => ⟨o, h, hu⟩⟩

theorem KeepsBodies.trans {H₁ H₂ H₃ : LeanHeap} (h₁ : KeepsBodies H₁ H₂) (h₂ : KeepsBodies H₂ H₃) :
    KeepsBodies H₁ H₃ :=
  ⟨fun b ob h => by
    obtain ⟨ob₂, h₂', e₂⟩ := h₂.1 b ob h
    obtain ⟨ob₁, h₁', e₁⟩ := h₁.1 b ob₂ h₂'
    exact ⟨ob₁, h₁', e₂.trans e₁⟩,
   fun c o h hu => by
    obtain ⟨o₂, h2, hu2⟩ := h₁.2 c o h hu
    exact h₂.2 c o₂ h2 hu2⟩

theorem KeepsBodies.incEach {H : LeanHeap} (hr : ∀ c o, H c = some o → RcRange o.1.rc)
    (ws : List Nat) : KeepsBodies H (H.incEach ws) :=
  ⟨fun _ _ h => by obtain ⟨o, ho, rfl⟩ := LeanHeap.incEach_some h; exact ⟨o, ho, rfl⟩,
   fun c o h hu => ⟨({ o.1 with rc := incIter o.1.rc (ws.count c) }, o.2),
     by simp [LeanHeap.incEach, h], incIter_logical_none (hr c o h) _ hu⟩⟩

theorem KeepsBodies.erase {H : LeanHeap} {a : Nat}
    (ha : ∀ o, H a = some o → (rcKind o.1.rc).logical.isSome) : KeepsBodies H (H.erase a) :=
  ⟨fun b ob h => by
    by_cases e : b = a
    · subst e; simp [LeanHeap.erase] at h
    · simp only [LeanHeap.erase, e, ite_false] at h; exact ⟨ob, h, rfl⟩,
   fun c o h hu => by
    have e : c ≠ a := fun e => by subst e; have := ha o h; rw [hu] at this; cases this
    exact ⟨o, by simp [LeanHeap.erase, e, h], hu⟩⟩

theorem DecRef.keepsBodies {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (hd : DecRef a V rd (.ok (V', rd'))) : KeepsBodies V.heap V'.heap :=
  ⟨fun _ _ h => by obtain ⟨o, ho, hb, -⟩ := hd.back h; exact ⟨o, ho, hb⟩,
   fun _ o h hu => ⟨o, hd.keep_untracked h hu, hu⟩⟩

theorem DecEach.keepsBodies : ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader},
    DecEach ws V rd V' rd' → KeepsBodies V.heap V'.heap
  | [], V, V', rd, rd', h => by
    simp only [DecEach] at h
    obtain ⟨rfl, -⟩ := h; exact KeepsBodies.refl _
  | w :: ws, V, V', rd, rd', h => by
    simp only [DecEach] at h
    split at h
    · exact DecEach.keepsBodies h
    · obtain ⟨V₁, rd₁, hd, h⟩ := h
      exact hd.keepsBodies.trans (DecEach.keepsBodies h)

theorem ReleaseClosure.keepsBodies {V V₁ : AllocView} {rd rd₁ : ByteReader} {f : Nat}
    (hr : ReleaseClosure f V rd V₁ rd₁) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc) :
    KeepsBodies V.heap V₁.heap := by
  obtain ⟨hdr, fn, ar, fixed, ho, hm⟩ := hr
  split at hm
  · next h1 =>
    obtain ⟨_, _, -, -, rfl, -⟩ := hm
    exact KeepsBodies.erase fun o h => by
      rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide
  · obtain ⟨V₂, rd₂, hI, hd⟩ := hm
    have hH : V₂.heap = V.heap.incEach (ObjBody.closure fn ar fixed).refs := by rw [hI.1]; rfl
    exact (show KeepsBodies V.heap V₂.heap by rw [hH]; exact KeepsBodies.incEach hrange _).trans
      hd.keepsBodies

/-- **A release keeps every object its drop of `f` cannot exhaust**, with
its body: an exclusive closure's free is of `f` alone, which its drop
exhausts; a shared one's increments keep every body, and the drop of
`f` after them exhausts only what it could before them
(`DropExhausts.of_incEach`). -/
theorem ReleaseClosure.keeps {V V₁ : AllocView} {rd rd₁ : ByteReader} {f : Nat}
    (hr : ReleaseClosure f V rd V₁ rd₁) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    {c : Nat} {o : Obj} (hc : V.heap c = some o) (hnex : ¬ DropExhausts V.heap f c) :
    ∃ o', V₁.heap c = some o' ∧ o'.2 = o.2 := by
  obtain ⟨hdr, fn, ar, fixed, ho, hm⟩ := hr
  split at hm
  · next h1 =>
    obtain ⟨_, _, -, -, rfl, -⟩ := hm
    have e : c ≠ f := fun e => hnex (by rw [e]; exact DropExhausts.of_rc_one ho h1)
    exact ⟨o, by simp [AllocView.freeObj, LeanHeap.erase, e, hc], rfl⟩
  · obtain ⟨V₂, rd₂, hI, hd⟩ := hm
    have hH : V₂.heap = V.heap.incEach (ObjBody.closure fn ar fixed).refs := by rw [hI.1]; rfl
    have hc2 : V₂.heap c = some ({ o.1 with
        rc := incIter o.1.rc ((ObjBody.closure fn ar fixed).refs.count c) }, o.2) := by
      rw [hH]; simp [LeanHeap.incEach, hc]
    obtain ⟨o', h', hb⟩ := hd.keeps_body hc2 fun hE => hnex (DropExhausts.of_incEach hrange (hH ▸ hE))
    exact ⟨o', h', hb⟩

/-- Every object of `V'` that was one of `V`'s keeps its extent and its
allocator blocks: with `KeepsBodies`, what the arms keep of the storage
(`CallState.ReadsLaid.entry_keeps`). -/
def KeepsStorage (V V' : AllocView) : Prop :=
  ∀ c o o', V.heap c = some o → V'.heap c = some o' →
    o'.extent = o.extent ∧ ∀ n, (c, n) ∈ V.blocks → (c, n) ∈ V'.blocks

theorem KeepsStorage.refl (V : AllocView) : KeepsStorage V V := fun _ _ _ h h' => by
  rw [h] at h'; cases h'; exact ⟨rfl, fun _ h => h⟩

theorem KeepsStorage.trans {V₁ V₂ V₃ : AllocView} (h₁ : KeepsStorage V₁ V₂) (h₂ : KeepsStorage V₂ V₃)
    (hk : KeepsBodies V₂.heap V₃.heap) : KeepsStorage V₁ V₃ := fun c o o' h h' => by
  obtain ⟨o₂, h₂', -⟩ := hk.1 c o' h'
  obtain ⟨e₁, b₁⟩ := h₁ c o o₂ h h₂'
  obtain ⟨e₂, b₂⟩ := h₂ c o₂ o' h₂' h'
  exact ⟨e₂.trans e₁, fun n hn => b₂ n (b₁ n hn)⟩

theorem DecRef.keepsStorage {V V' : AllocView} {rd rd' : ByteReader} {a : Nat}
    (hd : DecRef a V rd (.ok (V', rd'))) : KeepsStorage V V' := fun c o o' h h' => by
  obtain ⟨o₀, h₀, -, he, -⟩ := hd.back h'
  rw [h] at h₀; cases h₀
  exact ⟨he, fun _ hn => hd.blocks_of_live hn fun e => by simp only at e; rw [h'] at e; cases e⟩

theorem DecEach.keepsStorage : ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader},
    DecEach ws V rd V' rd' → KeepsStorage V V'
  | [], V, V', rd, rd', h => by
    simp only [DecEach] at h
    obtain ⟨rfl, -⟩ := h; exact KeepsStorage.refl _
  | w :: ws, V, V', rd, rd', h => by
    simp only [DecEach] at h
    split at h
    · exact DecEach.keepsStorage h
    · obtain ⟨V₁, rd₁, hd, h⟩ := h
      exact hd.keepsStorage.trans (DecEach.keepsStorage h) (DecEach.keepsBodies h)

theorem IncEach.keepsStorage {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : IncEach ws V rd V' rd') : KeepsStorage V V' := fun c o o' h h' => by
  rw [hI.1] at h'
  simp only [h, Option.map_some, Option.some.injEq] at h'
  subst h'
  obtain ⟨hdr, b⟩ := o
  refine ⟨by cases b <;> rfl, fun _ hn => ?_⟩
  rw [hI.1]; exact hn

theorem KeepsStorage.erase {V V' : AllocView} {a : Nat} (hh : V'.heap = V.heap.erase a)
    (hb : V'.blocks = V.blocks.filter fun b => b.1 ≠ a) : KeepsStorage V V' := fun c o o' h h' => by
  rw [hh] at h'
  obtain ⟨hca, h₀⟩ := LeanHeap.erase_some h'
  rw [h] at h₀; cases h₀
  refine ⟨rfl, fun n hn => ?_⟩
  rw [hb]; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hn, hca⟩

theorem ReleaseClosure.keepsStorage {V V₁ : AllocView} {rd rd₁ : ByteReader} {f : Nat}
    (hr : ReleaseClosure f V rd V₁ rd₁) : KeepsStorage V V₁ := by
  obtain ⟨hdr, fn, ar, fixed, ho, hm⟩ := hr
  split at hm
  · obtain ⟨_, _, -, -, rfl, -⟩ := hm
    exact KeepsStorage.erase rfl rfl
  · obtain ⟨V₂, rd₂, hI, hd⟩ := hm
    exact hI.keepsStorage.trans hd.keepsStorage hd.keepsBodies

/-! ## The arms with the skips before them -/

section Arms

variable {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader} {held : Nat → Nat} {L K : List InFlight}
  {D : List Nat} {f : Nat}

/-- **`ReleaseClosure` after earlier skips** (`ReleaseClosure.globalInv`):
`K` stays at untracked counts, and the release's skips are at untracked
counts after it, the increments' (`IncEachSkips.untracked`) and the
drop's (`DecRef.skips_untracked`). -/
theorem ReleaseClosure.globalInv_skips (h : GlobalInv V held (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hf : 1 ≤ held f)
    (hex : ∀ o, V.heap f = some o → o.1.rc = 1 →
      StaleOnly (L ++ K) f ∧ ∀ x ∈ L ++ K, x.src ≠ some f)
    (hsh : ∀ o, V.heap f = some o → o.1.rc ≠ 1 →
      (∀ w ∈ o.2.refs, w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc) ∧
      DropLedgerOK (L ++ K) (V.heap.incEach o.2.refs) f)
    (hr : ReleaseClosure f V rd V₁ rd₁) :
    ∃ o, V.heap f = some o ∧ ∃ K₂, UntrackedSkips V₁.heap (K ++ K₂) ∧
      GlobalInv V₁ (fun c => held c + o.2.refs.count c - single f c) (L ++ (K ++ K₂)) D := by
  obtain ⟨o, ho, L₂, h1, h2, hG⟩ := ReleaseClosure.globalInv h hf hex hsh hr
  refine ⟨o, ho, L₂, ?_, by rwa [List.append_assoc] at hG⟩
  obtain ⟨hdr, fn, ar, fixed, ho', hm⟩ := hr
  rw [ho] at ho'; cases ho'
  by_cases hrc : hdr.rc = 1
  · rw [h1 hrc, List.append_nil]
    simp only [hrc, ite_true] at hm
    obtain ⟨_, _, -, -, rfl, -⟩ := hm
    exact hK.keep fun c oc hc hu => by
      have e : c ≠ f := fun e => by
        subst e; rw [ho] at hc; cases hc; simp only [hrc] at hu; exact absurd hu (by decide)
      simp [AllocView.freeObj, LeanHeap.erase, e, hc]
  · obtain ⟨L₃, L₄, hI₃, hD₄, rfl⟩ := h2 hrc
    simp only [hrc, ite_false] at hm
    obtain ⟨V₂, rd₂, hI, hd⟩ := hm
    have hH : V₂.heap = V.heap.incEach (ObjBody.closure fn ar fixed).refs := by rw [hI.1]; rfl
    rw [← List.append_assoc]
    refine UntrackedSkips.append (UntrackedSkips.keep ?_ fun c o hc hu => hd.keep_untracked hc hu)
      (hd.skips_untracked (by rw [hH]; exact hD₄))
    rw [hH]
    exact (hK.incEach hrange _).append (hI₃.untracked hrange)

/-- **`fix_args` after earlier skips** (`FixArgs.globalInv`): the fresh
closure's address had no object, `K` stays at untracked counts, and the
release's skips are at untracked counts after it. -/
theorem FixArgs.globalInv_skips {E : RuntimeEnv A} {args : List Nat} {r : Nat}
    (h : GlobalInv V held (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hargs : ∀ c, (args.filter fun w => !decide (IsScalar w)).count c + single f c ≤ held c)
    (hex : ∀ o, V.heap f = some o → o.1.rc = 1 →
      StaleOnly (L ++ K) f ∧ ∀ x ∈ L ++ K, x.src ≠ some f)
    (hsh : ∀ hdr fn ar fixed, V.heap f = some (hdr, .closure fn ar fixed) → hdr.rc ≠ 1 →
      (∀ w ∈ (ObjBody.closure fn ar fixed).refs,
        w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc) ∧
      DropLedgerOK (L ++ K)
        ((V.heap.set r (fixArgsObj fn ar (fixed ++ args))).incEach
          (ObjBody.closure fn ar fixed).refs) f)
    (hr : FixArgs E f args V rd (.ok (r, V', rd'))) :
    V.heap r = none ∧ ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun c => held c + single r c -
        (args.filter fun w => !decide (IsScalar w)).count c - single f c) (L ++ (K ++ K₂)) D := by
  obtain ⟨hdr, fn, ar, fixed, ho, hrn, L₂, h1, h2, hG⟩ := FixArgs.globalInv h hext hargs hex hsh hr
  refine ⟨hrn, L₂, ?_, by rwa [List.append_assoc] at hG⟩
  obtain ⟨hdr', fn', ar', fixed', ho', -, rd₁, -, -, hrel⟩ := hr
  rw [ho] at ho'; cases ho'
  have hrf : r ≠ f := fun e => by rw [e, ho] at hrn; cases hrn
  let H₁ := V.heap.set r (fixArgsObj fn ar (fixed ++ args))
  have hK₁ : UntrackedSkips H₁ K :=
    hK.keep fun c o hc _ => by
      have e : c ≠ r := fun e => by rw [e, hrn] at hc; cases hc
      simp [H₁, LeanHeap.set, e, hc]
  have hrange₁ : ∀ c o, H₁ c = some o → RcRange o.1.rc := fun c o hc => by
    by_cases e : c = r
    · subst e; simp only [H₁, LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
      simp only [fixArgsObj]; exact ⟨by decide, by decide⟩
    · simp only [H₁, LeanHeap.set, e, ite_false] at hc; exact hrange c o hc
  obtain ⟨hdr'', fn'', ar'', fixed'', ho'', hm⟩ := hrel
  have ho₁ : (V.addObj r (fixArgsObj fn ar (fixed ++ args))).heap f =
      some (hdr, .closure fn ar fixed) := by
    simp [AllocView.addObj, LeanHeap.set, Ne.symm hrf, ho]
  rw [ho₁] at ho''; cases ho''
  by_cases hrc : hdr.rc = 1
  · rw [h1 hrc, List.append_nil]
    simp only [hrc, ite_true] at hm
    obtain ⟨_, _, -, -, rfl, -⟩ := hm
    exact hK₁.keep fun c oc hc hu => by
      have e : c ≠ f := fun e => by
        subst e; rw [show H₁ c = some (hdr, .closure fn ar fixed) from ho₁] at hc; cases hc
        simp only [hrc] at hu; exact absurd hu (by decide)
      simp only [AllocView.freeObj, AllocView.addObj, LeanHeap.erase, e, ite_false]; exact hc
  · obtain ⟨L₃, L₄, hI₃, hD₄, rfl⟩ := h2 hrc
    simp only [hrc, ite_false] at hm
    obtain ⟨V₂, rd₂, hI, hd⟩ := hm
    have hH : V₂.heap = H₁.incEach (ObjBody.closure fn ar fixed).refs := by rw [hI.1]; rfl
    rw [← List.append_assoc]
    refine UntrackedSkips.append (UntrackedSkips.keep ?_ fun c o hc hu => hd.keep_untracked hc hu)
      (hd.skips_untracked (by rw [hH]; exact hD₄))
    rw [hH]
    refine (hK₁.incEach hrange₁ _).append ((hI₃.untracked hrange).keep fun c o hc _ => ?_)
    have e : c ≠ r := fun e => by
      subst e; simp [LeanHeap.incEach, hrn] at hc
    simpa [H₁, LeanHeap.incEach, LeanHeap.set, e] using hc

end Arms

/-! ## A call's state at an application's entry -/

section Entry

variable {G G' Q : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
  {s : CallState}

/-- **The ledger premise carries over a transition** each of whose
objects is one of the state's with its body, or one whose references
the state reads; whose tokens and roots the state reads or are at
addresses without an object; that keeps every object at an untracked
count at one; and that keeps each kept object and each source of an
attributed pending increment with its body (`CallReads.next_gen`). -/
theorem CallReads.next_of {B held : Nat → Nat} {t : CallState}
    (h : GlobalCount s.view.heap held (L ++ K) D) (hR : CallReads G B L D s)
    (hroot : ∀ q, 0 < t.held q ∨ G q → s.Reads G q ∨ s.view.heap q = none)
    (hbody : ∀ b ob', t.view.heap b = some ob' → (∃ ob, s.view.heap b = some ob ∧ ob'.2 = ob.2) ∨
      ∀ c ∈ ob'.2.refs, s.Reads G c)
    (hkeep : ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none)
    (hkk : ∀ c o, (Kept B L D s.view.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) →
      s.view.heap c = some o → ∃ o', t.view.heap c = some o' ∧ o'.2 = o.2) :
    CallReads G B L D t :=
  hR.next_gen h ⟨fun c hc => Reachable.back_fresh hroot (fun b ob' c hb hob' hm => by
    rcases hbody b ob' hob' with ⟨ob, hob, he⟩ | hr
    · rcases hb with hb | hb
      · exact .inl (.edge hb hob (he ▸ hm))
      · rw [hb] at hob; cases hob
    · exact .inl (hr c hm)) hc, hkeep⟩ hkk

/-- Or one that keeps what is kept (`Kept`) and each source of an
attributed pending increment with its body (`CallReads.next_kept`). -/
theorem CallReads.next_of_kept {B held : Nat → Nat} {t : CallState}
    (h : GlobalCount s.view.heap held (L ++ K) D) (hR : CallReads G B L D s)
    (hroot : ∀ q, 0 < t.held q ∨ G q → s.Reads G q ∨ s.view.heap q = none)
    (hbody : ∀ b ob', t.view.heap b = some ob' → (∃ ob, s.view.heap b = some ob ∧ ob'.2 = ob.2) ∨
      ∀ c ∈ ob'.2.refs, s.Reads G c)
    (hkeep : ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none)
    (hkt : ∀ x ∈ L, x.src = none → ∀ o, s.view.heap x.target = some o →
      (rcKind o.1.rc).logical.isSome → Kept B L D s.view.heap x.target →
      Kept B L D t.view.heap x.target)
    (hes : ∀ c o b, 0 < L.count (.edgeInc c b) → s.view.heap c = some o →
      ∃ o', t.view.heap c = some o' ∧ o'.2 = o.2) :
    CallReads G B L D t :=
  hR.next_kept h ⟨fun c hc => Reachable.back_fresh hroot (fun b ob' c hb hob' hm => by
    rcases hbody b ob' hob' with ⟨ob, hob, he⟩ | hr
    · rcases hb with hb | hb
      · exact .inl (.edge hb hob (he ▸ hm))
      · rw [hb] at hob; cases hob
    · exact .inl (hr c hm)) hc, hkeep⟩ hkt hes

/-- On a transition that keeps the bodies (`KeepsBodies`), with tokens
and roots the state reads. -/
theorem CallReads.next_keeps {B held : Nat → Nat} {t : CallState}
    (h : GlobalCount s.view.heap held (L ++ K) D) (hR : CallReads G B L D s)
    (hroot : ∀ q, 0 < t.held q ∨ G q → s.Reads G q) (hk : KeepsBodies s.view.heap t.view.heap)
    (hkk : ∀ c o, (Kept B L D s.view.heap c ∨ ∃ b, 0 < L.count (.edgeInc c b)) →
      s.view.heap c = some o → ∃ o', t.view.heap c = some o' ∧ o'.2 = o.2) :
    CallReads G B L D t :=
  CallReads.next_of h hR (fun q hq => .inl (hroot q hq)) (fun b ob' hb => .inl (hk.1 b ob' hb)) hk.2
    hkk

/-- For other roots and tokens on the same heap, reading less. -/
theorem CallReads.of_roots {B : Nat → Nat} {t : CallState} (h : CallReads G B L D s)
    (hh : t.view.heap = s.view.heap) (hr : ∀ q, 0 < t.held q ∨ G' q → 0 < s.held q ∨ G q) :
    CallReads G' B L D t := by
  have hc' : ∀ c, t.Reads G' c → s.Reads G c := fun c hc => by
    unfold CallState.Reads at hc ⊢; rw [hh] at hc; exact hc.mono_roots hr
  exact ⟨fun x hx c hc => h.cleanSource x hx c (hc' c hc), by rw [hh]; exact h.edgeBacked,
    fun x hx c hc => by rw [hh]; exact h.target x hx c (hc' c hc)⟩

/-- For a larger base: a larger base only raises the balances. -/
theorem CallReads.mono_base {B B' : Nat → Nat} (h : CallReads G B L D s) (hB : ∀ q, B q ≤ B' q) :
    CallReads G B' L D s :=
  ⟨h.cleanSource, h.edgeBacked, fun x hx c hc e o ho ht =>
    (h.target x hx c hc e o ho ht).imp_right (Kept.mono_base hB)⟩

/-- The premise `DecEach.globalInv_reads` asks, for words whose reach the
call reads. -/
theorem CallReads.forDrops {B : Nat → Nat} (hR : CallReads G B L D s) {X : Nat → Prop}
    (hX : ∀ c, Reachable s.view.heap X c → s.Reads G c) :
    ∀ x ∈ L, ∀ c o, Reachable s.view.heap X c → s.view.heap c = some o →
      (rcKind o.1.rc).logical.isSome → x.src ≠ some c ∧ (∀ b, x ≠ .edgeInc c b) ∧
        (x.target = c → x.src.isSome ∨ Kept B L D s.view.heap c) :=
  fun x hx c o hc ho ht => ⟨(hR.cleanSource x hx c (hX c hc)).1, (hR.cleanSource x hx c (hX c hc)).2,
    fun e => hR.target x hx c (hX c hc) e o ho ht⟩

/-- The references of an object the call reads are allocated objects not
being deleted, at counts in range. -/
theorem CallGlobal.refs_live_reads {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hG : ∀ g, G g → 0 < ext g) (hR : CallReads G B L D s) {b : Nat} {ob : Obj} (hb : s.Reads G b)
    (hob : s.view.heap b = some ob) :
    ∀ w ∈ ob.2.refs, w ∉ D ∧ ∃ ow, s.view.heap w = some ow ∧ RcRange ow.1.rc := fun w hw => by
  refine ⟨h.not_mem_D hG hR (.edge hb hob hw), ?_⟩
  cases hw' : s.view.heap w with
  | some ow => exact ⟨ow, rfl, (h.objs w ow hw').1⟩
  | none =>
    exfalso
    have k := (h.inv.1.unref (.inr hw')).2.2 b ob hob
    have hpos := List.count_pos_iff.mpr hw
    rw [k] at hpos
    rcases List.mem_append.mp (List.count_pos_iff.mp hpos) with hx | hx
    · exact (hR.cleanSource _ hx b hb).1 rfl
    · have := h.skips.src hx; simp [InFlight.src] at this

/-- **What the closure arms ask of a closure `f` the call holds**: its
count at 1, it is the call's alone (`CallGlobal.exclusiveOK`); its
references allocated, not being deleted, at counts in range; and its
drop's ledger condition (`CallGlobal.dropLedgerOK`), on the ledger with
the skips. -/
theorem CallGlobal.closureOK {B : Nat → Nat} (h : CallGlobal ext L D s K)
    (hG : ∀ g, G g → 0 < ext g) (hB : ∀ q, B q ≤ ext q) (hR : CallReads G B L D s) {f : Nat}
    (hf : 0 < s.held f) :
    (∀ o, s.view.heap f = some o → o.1.rc = 1 →
      StaleOnly (L ++ K) f ∧ ∀ x ∈ L ++ K, x.src ≠ some f) ∧
    (∀ o, s.view.heap f = some o → ∀ w ∈ o.2.refs,
      w ∉ D ∧ ∃ ow, s.view.heap w = some ow ∧ RcRange ow.1.rc) ∧
    DropLedgerOK (L ++ K) s.view.heap f :=
  ⟨fun o ho h1 => by
    obtain ⟨hst, hsrc⟩ := h.exclusiveOK hB hR hf ho h1
    exact ⟨h.skips.staleOnly ho (by rw [h1]; decide) hst, h.skips.no_src hsrc⟩,
   fun _ ho => h.refs_live_reads hG hR (.root (.inl hf)) ho,
   h.skips.dropLedgerOK (h.dropLedgerOK hB hR hf)⟩

/-- The tokens of `rest` move to the references outside the call. -/
theorem CallGlobal.frame_out {l rest : List Nat} {V : AllocView} {rd : ByteReader}
    (h : CallGlobal ext L D (CallState.entry (l ++ rest) V rd) K) :
    CallGlobal (fun q => ext q + argRefs rest q) L D (CallState.entry l V rd) K :=
  CallGlobal.entry (h.inv.congr_held fun q => by
    show ext q + argRefs (l ++ rest) q = ext q + argRefs rest q + argRefs l q
    rw [argRefs_append]; omega) h.skips h.objs

/-- And back. -/
theorem CallGlobal.frame_in {l rest : List Nat} {V : AllocView} {rd : ByteReader}
    (h : CallGlobal (fun q => ext q + argRefs rest q) L D (CallState.entry l V rd) K) :
    CallGlobal ext L D (CallState.entry (l ++ rest) V rd) K :=
  CallGlobal.entry (h.inv.congr_held fun q => by
    show ext q + argRefs rest q + argRefs l q = ext q + argRefs (l ++ rest) q
    rw [argRefs_append]; omega) h.skips h.objs

theorem argRefs_singleton (g q : Nat) : argRefs [g] q = resultRefs g q := by
  simp only [argRefs, resultRefs, List.count_singleton]
  by_cases hq : IsScalar q
  · by_cases e : q = g
    · subst e; simp [hq]
    · simp [hq, e]
  · by_cases e : q = g
    · subst e; simp [hq]
    · simp [hq, e, Ne.symm e]

end Entry

/-! ## The layout through the arms -/

section Layout

variable {X R Q : Nat → Prop} {V V₁ V' : AllocView} {rd rd₁ rd' : ByteReader} {f : Nat}
  {resv : List (Nat × Nat)}

theorem DecRef.rcRange {a : Nat} (hd : DecRef a V rd (.ok (V', rd')))
    (hr : ∀ c o, V.heap c = some o → RcRange o.1.rc) : ∀ c o, V'.heap c = some o → RcRange o.1.rc :=
  fun c _ hc => by
    obtain ⟨o, ho, -, -, k, hk⟩ := hd.back hc
    exact decN_range (hr c o ho) hk

theorem IncEach.rcRange {ws : List Nat} (h : IncEach ws V rd V' rd')
    (hr : ∀ c o, V.heap c = some o → RcRange o.1.rc) : ∀ c o, V'.heap c = some o → RcRange o.1.rc :=
  fun c o hc => by
    have hH : V'.heap = V.heap.incEach ws := by rw [h.1]; rfl
    rw [hH] at hc
    obtain ⟨o₀, ho, rfl⟩ := LeanHeap.incEach_some hc
    exact (incIter_countStep (hr c o₀ ho) _).2

theorem IncEach.pending {ws : List Nat} (h : IncEach ws V rd V' rd') : V'.pending = V.pending := by
  rw [h.1]

theorem DecEach.rcRange : ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader},
    DecEach ws V rd V' rd' → (∀ c o, V.heap c = some o → RcRange o.1.rc) →
      ∀ c o, V'.heap c = some o → RcRange o.1.rc
  | [], _, _, _, _, h, hr => by
    simp only [DecEach] at h
    obtain ⟨rfl, -⟩ := h; exact hr
  | w :: ws, V, V', rd, rd', h, hr => by
    simp only [DecEach] at h
    split at h
    · exact DecEach.rcRange h hr
    · obtain ⟨V₁, rd₁, hd, h⟩ := h
      exact DecEach.rcRange h (hd.rcRange hr)

theorem DecEach.pending : ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader},
    DecEach ws V rd V' rd' → V'.pending = V.pending
  | [], _, _, _, _, h => by
    simp only [DecEach] at h
    obtain ⟨rfl, -⟩ := h; rfl
  | w :: ws, V, V', rd, rd', h => by
    simp only [DecEach] at h
    split at h
    · exact DecEach.pending h
    · obtain ⟨V₁, rd₁, hd, h⟩ := h
      rw [DecEach.pending h, hd.pending]

/-- `lean_dec` of each word in turn keeps the layout. -/
theorem AllocView.LaidOff.decEach : ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader},
    V.LaidOff A X rd → DecEach ws V rd V' rd' → V'.LaidOff A X rd'
  | [], _, _, _, _, hV, h => by
    simp only [DecEach] at h
    obtain ⟨rfl, rfl⟩ := h; exact hV
  | w :: ws, V, V', rd, rd', hV, h => by
    simp only [DecEach] at h
    split at h
    · exact AllocView.LaidOff.decEach hV h
    · obtain ⟨V₁, rd₁, hd, h⟩ := h
      exact AllocView.LaidOff.decEach (hV.drop hd) h

theorem ReleaseClosure.rcRange (h : ReleaseClosure f V rd V₁ rd₁)
    (hr : ∀ c o, V.heap c = some o → RcRange o.1.rc) : ∀ c o, V₁.heap c = some o → RcRange o.1.rc := by
  obtain ⟨hdr, fn, ar, fixed, -, hm⟩ := h
  split at hm
  · obtain ⟨_, _, -, -, rfl, -⟩ := hm
    intro c o hc
    simp only [AllocView.freeObj, LeanHeap.erase] at hc
    split at hc
    · cases hc
    · exact hr c o hc
  · obtain ⟨V₂, rd₂, hi, hd⟩ := hm
    exact hd.rcRange (hi.rcRange hr)

theorem ReleaseClosure.pending (h : ReleaseClosure f V rd V₁ rd₁) : V₁.pending = V.pending := by
  obtain ⟨hdr, fn, ar, fixed, -, hm⟩ := h
  split at hm
  · obtain ⟨_, _, -, -, rfl, -⟩ := hm; rfl
  · obtain ⟨V₂, rd₂, hi, hd⟩ := hm
    rw [hd.pending, hi.pending]

/-- A release keeps the layout. -/
theorem AllocView.LaidOff.releaseClosure (hV : V.LaidOff A X rd) (h : ReleaseClosure f V rd V₁ rd₁) :
    V₁.LaidOff A X rd₁ := by
  obtain ⟨hdr, fn, ar, fixed, -, hm⟩ := h
  split at hm
  · exact hV.freeObject hm
  · obtain ⟨V₂, rd₂, hi, hd⟩ := hm
    exact (hV.incEach hi).drop hd

theorem FixArgs.rcRange {E : RuntimeEnv A} {args : List Nat} {r : Nat}
    (h : FixArgs E f args V rd (.ok (r, V', rd')))
    (hr : ∀ c o, V.heap c = some o → RcRange o.1.rc) : ∀ c o, V'.heap c = some o → RcRange o.1.rc := by
  obtain ⟨hdr, fn, ar, fixed, -, -, rd₁, -, -, hrel⟩ := h
  refine hrel.rcRange fun c o hc => ?_
  simp only [AllocView.addObj, LeanHeap.set] at hc
  split at hc
  · cases hc; simp only [fixArgsObj]; exact ⟨by decide, by decide⟩
  · exact hr c o hc

theorem FixArgs.pending {E : RuntimeEnv A} {args : List Nat} {r : Nat}
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) : V'.pending = V.pending := by
  obtain ⟨hdr, fn, ar, fixed, -, -, rd₁, -, -, hrel⟩ := h
  rw [hrel.pending]; rfl

/-- `fix_args` keeps the layout. -/
theorem AllocView.LaidOff.fixArgs {E : RuntimeEnv A} {args : List Nat} {r : Nat}
    (hV : V.LaidOff A X rd) (h : FixArgs E f args V rd (.ok (r, V', rd'))) : V'.LaidOff A X rd' := by
  obtain ⟨hdr, fn, ar, fixed, -, hfr, rd₁, hw, ho, hrel⟩ := h
  exact (hV.addObj hfr hw ho).1.releaseClosure hrel

theorem LeanHeap.erase_rcRange {H : LeanHeap} {a : Nat} (hr : ∀ c o, H c = some o → RcRange o.1.rc) :
    ∀ c o, H.erase a c = some o → RcRange o.1.rc := fun c o hc => by
  simp only [LeanHeap.erase] at hc
  split at hc
  · cases hc
  · exact hr c o hc

theorem LeanHeap.set_rcRange {H : LeanHeap} {a : Nat} {o' : Obj}
    (hr : ∀ c o, H c = some o → RcRange o.1.rc) (ha : RcRange o'.1.rc) :
    ∀ c o, H.set a o' c = some o → RcRange o.1.rc := fun c o hc => by
  simp only [LeanHeap.set] at hc
  split at hc
  · cases hc; exact ha
  · exact hr c o hc

/-- What the threads and the call refer to is an object: an address
without one is unreferenced (`GlobalInv`). -/
theorem CallGlobal.live {ext : Nat → Nat} {L K : List InFlight} {D : List Nat} {s : CallState}
    (h : CallGlobal ext L D s K) {q : Nat} (hq : 0 < ext q + s.held q) : s.view.heap.Live q := by
  cases hn : s.view.heap q with
  | some _ => simp [LeanHeap.Live, hn]
  | none =>
    have h0 : ext q + s.held q = 0 := (h.inv.1.unref (.inr hn)).1
    omega

/-- The counts in range and the extents positive, from the counts in
range and the layout. -/
theorem CallGlobal.entry_laid {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {args : List Nat} (hl : (CallState.entry args V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs args q) (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hr : ∀ c o, V.heap c = some o → RcRange o.1.rc) :
    CallGlobal ext L D (CallState.entry args V rd) K :=
  CallGlobal.entry h hK fun c o ho => ⟨hr c o ho, by have := (hl.ok ho).2; omega⟩

/-- **The layout and storage from an application's state carry over a
transition** between entry states, as `CallState.ReadsLaid.next`, the
caller's reserved blocks staying pending. -/
theorem CallState.ReadsLaid.entry_of {args args' : List Nat}
    (h : (CallState.entry args V rd).ReadsLaid A R resv)
    (hV : ∀ X : Nat → Prop, (∀ c o, (CallState.entry args V rd).Reads R c → V.heap c = some o → ¬ X c) →
      V.LaidOff A X rd → V'.LaidOff A X rd')
    (hroot : ∀ q, 0 < argRefs args' q ∨ R q → (CallState.entry args V rd).Reads R q ∨ V.heap q = none)
    (hbody : ∀ b ob', V'.heap b = some ob' → (∃ ob, V.heap b = some ob ∧ ob'.2 = ob.2) ∨
      ∀ c ∈ ob'.2.refs, (CallState.entry args V rd).Reads R c)
    (hfresh : ∀ c o', V.heap c = none → V'.heap c = some o' →
      (rcKind o'.1.rc).logical.isSome → AllocBacked V' c o' ∧ Packable c)
    (hsurv : ∀ c o o', (CallState.entry args V rd).Reads R c → V.heap c = some o →
      V'.heap c = some o' → (rcKind o'.1.rc).logical.isSome →
      (rcKind o.1.rc).logical.isSome ∧ (AllocBacked V c o → AllocBacked V' c o'))
    (hres : ∀ b ∈ resv, b ∈ V.pending → b ∈ V'.pending) :
    (CallState.entry args' V' rd').ReadsLaid A R resv :=
  h.next hV (CallState.reads_back (t := CallState.entry args' V' rd') hroot hbody) hfresh hsurv
    (fun _ h => by cases h) fun b hb =>
    ⟨hres b hb (h.reserved b hb).1, List.not_mem_nil, List.not_mem_nil⟩

/-- On a transition that keeps the bodies (`KeepsBodies`) and the
storage (`KeepsStorage`), with tokens and roots the state reads. -/
theorem CallState.ReadsLaid.entry_keeps {args args' : List Nat}
    (h : (CallState.entry args V rd).ReadsLaid A R resv)
    (hV : ∀ X : Nat → Prop, (∀ c o, (CallState.entry args V rd).Reads R c → V.heap c = some o → ¬ X c) →
      V.LaidOff A X rd → V'.LaidOff A X rd')
    (hroot : ∀ q, 0 < argRefs args' q ∨ R q → (CallState.entry args V rd).Reads R q)
    (hk : KeepsBodies V.heap V'.heap) (hs : KeepsStorage V V')
    (hres : ∀ b ∈ resv, b ∈ V.pending → b ∈ V'.pending) :
    (CallState.entry args' V' rd').ReadsLaid A R resv :=
  h.entry_of hV (fun q hq => .inl (hroot q hq)) (fun b ob' hb => .inl (hk.1 b ob' hb))
    (fun c o' hn ho' _ => by obtain ⟨o, ho, -⟩ := hk.1 c o' ho'; rw [hn] at ho; cases ho)
    (DropStorage.surv_of (s := CallState.entry args V rd) (t := CallState.entry args' V' rd')
      (fun c o o' ho ho' => by
        obtain ⟨o₀, h₀, hb⟩ := hk.1 c o' ho'
        cases h₀.symm.trans ho
        exact ⟨hb, hs c o o' ho ho'⟩) hk.2) hres

end Layout

/-! ## Legality at the layout of an entry -/

/-- **Every code spec of `S` is legal at every entry whose bytes lay out
what it reads** (trusted, docs/TRUST.md): from any entry state on 64-bit
argument words at which the spec's precondition holds, at which
everything the call reads from its arguments and declared globals is an
object (no dangling reference on the read graph; the unread heap need
not be closed), at which no object at count 1 is held by more than one
of its arguments (the local ownership bound a drop relies on, which
`RCSoundMT` gives sequentially and the global invariant at an exclusive
object, `CallGlobal.exclusiveOK` and `GlobalInv.exclusive`, without either
counting every edge), and whose bytes encode every object the call reads, at
counts in range as `ObjAt` has them, allocator-backed and packable at
tracked counts (`CallState.ReadsLaid`, the other objects at object
addresses and apart). Neither `RCSoundMT` nor a closed heap is asked of
the entry, so it holds at a state over the global invariant (`ApplyAux.callGlobal_events`)
as at the sequential one (`CodeSpecs.LegalLaid.legal`): a table of
specs proves its legality once, here, for both. -/
def CodeSpecs.LegalLaid (E : RuntimeEnv A) (S : CodeSpecs) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ args V rd, (∀ w ∈ args, w < addrSpace) →
    (∀ c, (CallState.entry args V rd).Reads spec.globals c → V.heap.Live c) →
    (∀ c o, V.heap c = some o → o.1.rc = 1 → argRefs args c ≤ 1) →
    (CallState.entry args V rd).ReadsLaid A spec.globals [] → spec.Pre args V rd →
      spec.Legal E args V rd

/-- Legal at the layout, legal at the sequential entry: `EntryOK`'s view
is consistent (`AllocView.WF`), so its bytes lay out the whole view and
its heap is closed. -/
theorem CodeSpecs.LegalLaid.legal {E : RuntimeEnv A} {S : CodeSpecs} (h : CodeSpecs.LegalLaid E S) :
    CodeSpecs.Legal E S :=
  fun fn spec hs _ args V rd hw hE hpre =>
    h fn spec hs args V rd hw
      (fun c hc => hc.live hE.wf.1.2.1
        fun q hq => hq.elim (hE.held_live q) fun hg => hE.ext_live q (hE.globals q hg))
      (fun c o ho h1 => by
        obtain ⟨S, -, hb⟩ := hE.sound
        have := hb c o 1 ho (by rw [h1]; rfl)
        simp only [CallState.entry] at this
        omega)
      (CallState.ReadsLaid.of_laid hE.wf.laid hE.storage (fun _ h => by cases h) fun _ h => by cases h)
      hpre

/-- **Every code spec of `S` is legal at every entry whose bytes lay out
what it reads, its exchanges admitted** (trusted, docs/TRUST.md):
`CodeSpecs.LegalLaid` with `CodeSpec.LegalX` for `CodeSpec.Legal`, at the
same entries. `CodeSpecs.LegalLaid` gives it
(`CodeSpecs.LegalLaid.legalLaidX`), and it gives `CodeSpecs.LegalX`
(`CodeSpecs.LegalLaidX.legalX`). -/
def CodeSpecs.LegalLaidX (E : RuntimeEnv A) (S : CodeSpecs) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ args V rd, (∀ w ∈ args, w < addrSpace) →
    (∀ c, (CallState.entry args V rd).Reads spec.globals c → V.heap.Live c) →
    (∀ c o, V.heap c = some o → o.1.rc = 1 → argRefs args c ≤ 1) →
    (CallState.entry args V rd).ReadsLaid A spec.globals [] → spec.Pre args V rd →
      spec.LegalX E args V rd

/-- A table legal at the layout is legal there with exchanges admitted. -/
theorem CodeSpecs.LegalLaid.legalLaidX {E : RuntimeEnv A} {S : CodeSpecs}
    (h : CodeSpecs.LegalLaid E S) : CodeSpecs.LegalLaidX E S :=
  fun fn spec hs args V rd hw hl hu hW hpre => (h fn spec hs args V rd hw hl hu hW hpre).legalX

/-- Legal at the layout with exchanges, legal at the sequential entry
with exchanges (`CodeSpecs.LegalLaid.legal`'s argument). -/
theorem CodeSpecs.LegalLaidX.legalX {E : RuntimeEnv A} {S : CodeSpecs}
    (h : CodeSpecs.LegalLaidX E S) : CodeSpecs.LegalX E S :=
  fun fn spec hs _ args V rd hw hE hpre =>
    h fn spec hs args V rd hw
      (fun c hc => hc.live hE.wf.1.2.1
        fun q hq => hq.elim (hE.held_live q) fun hg => hE.ext_live q (hE.globals q hg))
      (fun c o ho h1 => by
        obtain ⟨S, -, hb⟩ := hE.sound
        have := hb c o 1 ho (by rw [h1]; rfl)
        simp only [CallState.entry] at this
        omega)
      (CallState.ReadsLaid.of_laid hE.wf.laid hE.storage (fun _ h => by cases h) fun _ h => by cases h)
      hpre

/-- **A table legal at the layout with exchanges, whose codes are
observed as operations alone, is legal at the layout** (`OpsOnly`
observations exchange nothing). -/
theorem CodeSpecs.LegalLaidX.legalLaid_of_opsOnly {E : RuntimeEnv A} {S : CodeSpecs}
    (h : CodeSpecs.LegalLaidX E S) (hops : CodeSpecs.OpsOnly S) : CodeSpecs.LegalLaid E S :=
  fun fn spec hs args V rd hw hl hu hW hpre io out hx =>
    let ⟨hp, hb⟩ := h fn spec hs args V rd hw hl hu hW hpre io out hx
    ⟨hp.sCallPost (by
      obtain ⟨obs, rfl⟩ := hops fn spec hs args V rd io out hx
      intro k x t hm
      simp [CallObs.toI] at hm), hb⟩

/-! ## The code's run -/

section Code

variable {R Q : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
  {resv : List (Nat × Nat)}

/-- **A sequential run keeps every object at an untracked count so**
(`StepBack`'s second clause at each event, as `IRun.callGlobal_reads`
derives each event's condition from the premise at entry): no operation
frees or retracks such an object, and a mark leaves its count untracked
(`StepBack.markMt`). -/
theorem IRun.keepsUntracked_reads {E : RuntimeEnv A} {G₀ : Nat → Prop} {s t : CallState}
    {evs : List CallEvent} (hr : IRun E G₀ s evs t) (hG₀ : ∀ g, G₀ g → R g)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q) :
    ∀ {Rs K : List InFlight}, CallEvent.Seq s evs → CallReads R B L D s →
      CallGlobal ext (L ++ Rs) D s K → UntrackedResets s.view.heap Rs →
      ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
        ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  induction hr with
  | nil s => exact fun _ _ _ _ c o hc hu => ⟨o, hc, hu⟩
  | @own s₁ t₁ u₁ evs₁ hs _ ih =>
    intro Rs K hseq hRd h hRs c o hc hu
    have hok₁ : StepLedgerOK G₀ L D s₁ t₁ := h.stepLedgerOK_resets hRs hG₀ hG hB hRd
    obtain ⟨K₁, -, h₁, hb⟩ := hs.callGlobal hG₀ (hok₁.resets hRs) h
    have hRd₁ := hRd.next_gen h.count_resets hb fun c o hc ho =>
      hs.keeps h c o ho fun _ ha => h.premise_not_exhausts_resets hRs hB hRd ha hc
    obtain ⟨o₁, hc₁, hu₁⟩ := hb.2 c o hc hu
    exact ih hseq hRd₁ h₁ (hRs.mono hb.2) c o₁ hc₁ hu₁
  | env _ _ => exact fun h _ _ _ => h.elim
  | mark hw _ _ hsame _ _ ih =>
    intro Rs K hseq hRd h hRs c o hc hu
    obtain ⟨hm, hseq'⟩ := hseq
    have hq := h.markQuiet_resets hRs hG hRd (fun hs => hw.resolve_left hs) fun hs => by
      obtain ⟨hV, hrd⟩ := hsame (.inl hs)
      subst hV hrd
      exact MarkMtResult.nil_of_same hm
    obtain ⟨M, R₁, -, -, h₁, hU₁⟩ := h.markMt hm hq
    rw [List.append_assoc] at h₁
    have hb := StepBack.markMt (G := R) hm
    have hRd₁ := hRd.next_gen h.count_resets hb fun c o _ ho => MarkMtResult.keeps hm c o ho
    obtain ⟨o₁, hc₁, hu₁⟩ := hb.2 c o hc hu
    exact ih hseq' hRd₁ h₁ ((hRs.mono hb.2).append hU₁) c o₁ hc₁ hu₁
  | refSwap _ _ _ => exact fun h _ _ _ => h.elim

/-- The roots of a code's run on `l` from an application's state on
`l ++ rest`: the roots `R` and the tokens of `rest`. It reads what the
application's state reads. -/
theorem entry_reads_frame {l rest : List Nat} {V : AllocView} {rd : ByteReader} {c : Nat} :
    (CallState.entry l V rd).Reads (fun q => R q ∨ 0 < argRefs rest q) c ↔
      (CallState.entry (l ++ rest) V rd).Reads R c := by
  constructor
  · intro h
    refine Reachable.mono_roots (fun q hq => ?_) h
    show 0 < argRefs (l ++ rest) q ∨ R q
    rw [argRefs_append]
    rcases hq with hq | hq | hq
    · exact .inl (by have : 0 < argRefs l q := hq; omega)
    · exact .inr hq
    · exact .inl (by omega)
  · intro h
    refine Reachable.mono_roots (fun q hq => ?_) h
    rcases hq with hq | hq
    · have hq : 0 < argRefs (l ++ rest) q := hq
      rw [argRefs_append] at hq
      by_cases h0 : 0 < argRefs l q
      · exact .inl h0
      · exact .inr (.inr (by omega))
    · exact .inr (.inl hq)

/-- And after the return, on the result `g`. -/
theorem result_roots_frame {g : Nat} {rest : List Nat} {q : Nat}
    (hq : 0 < argRefs (g :: rest) q ∨ R q) : 0 < resultRefs g q ∨ (R q ∨ 0 < argRefs rest q) := by
  rcases hq with hq | hq
  · have : 0 < argRefs ([g] ++ rest) q := hq
    rw [argRefs_append, argRefs_singleton] at this
    by_cases h0 : 0 < resultRefs g q
    · exact .inl h0
    · exact .inr (.inr (by omega))
  · exact .inr (.inl hq)

/-- **A closure's code is legal at an application's state**: from a
state on `l ++ rest` over the invariant, with the premise and the
layout, the code's legality at the layout of its entry on `l`
(`CodeSpecs.LegalLaid`'s premises, discharged here) holds: every
execution the spec admits is a legal run (`CallPost`). -/
theorem CodeCall.legal {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ : AllocView} {rd₀ : ByteReader}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    spec.Legal E l V₀ rd₀ := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  have hWg : (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] :=
    hW'.mono rfl rfl (fun c hc => hc.mono_roots fun q hq => hq.imp id fun h => .inl (hsub q h))
      (fun _ h => by cases h) fun _ h => by cases h
  have hlive : ∀ q, 0 < argRefs l q ∨ spec.globals q → V₀.heap.Live q := fun q hq => by
    have hpos : 0 < ext q + argRefs (l ++ rest) q := by
      rw [argRefs_append]
      rcases hq with hq | hq
      · omega
      · have := hG q (hsub q hq); omega
    exact hC.live hpos
  have hup : ∀ {c}, (CallState.entry l V₀ rd₀).Reads spec.globals c →
      (CallState.entry (l ++ rest) V₀ rd₀).Reads R c := fun hc =>
    entry_reads_frame.mp (hc.mono_roots fun q hq => hq.imp id fun h => .inl (hsub q h))
  have hlive' : ∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c :=
    fun c hc => by
      cases hc with
      | root hq => exact hlive c hq
      | edge hb hob hm =>
        obtain ⟨-, ow, how, -⟩ := hC.refs_live_reads hG hR (hup hb) hob _ hm
        have how : V₀.heap c = some ow := how
        simp [LeanHeap.Live, how]
  have hown : ∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1 := fun c o ho h1 => by
    by_cases hpos : 0 < argRefs l c
    · have ha : 0 < (CallState.entry (l ++ rest) V₀ rd₀).held c := by
        show 0 < argRefs (l ++ rest) c; rw [argRefs_append]; omega
      obtain ⟨hst, -⟩ := hC.exclusiveOK hB hR ha ho h1
      have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
      have hst' := hC.skips.staleOnly ho hta hst
      have h1' := (hC.inv.exclusive (own := fun q => ext q + argRefs (l ++ rest) q)
        (fun _ => Nat.le_refl _)
        (show 1 ≤ ext c + argRefs (l ++ rest) c by rw [argRefs_append]; omega) hst' ho h1).2.2.1
      have h1' : ext c + argRefs (l ++ rest) c = 1 := h1'
      rw [argRefs_append] at h1'; omega
    · omega
  exact hL hlive' hown hWg

/-- **A closure's code's return, as a call obeying the rules**: from an
application's state on `l ++ rest` over the invariant, with the premise
and the layout, the code's legality at the layout of its entry on `l`
(`CodeSpecs.LegalLaid`'s premises, discharged here) gives, for the
return `spec.Post` admits, an execution the spec admits to it whose run
is legal (`SCallPost`: the operation rules and the call's own marks). -/
theorem CodeCall.post_events {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    ∃ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) ∧
      SCallPost E spec.globals spec.policy l V₀ rd₀ io (.ok (g, V₂, rd₂)) := by
  obtain ⟨io, hx⟩ := hpost
  exact ⟨io, hx, (CodeCall.legal hW hsub hL hG hB hC hR io _ hx).1⟩


/-- `CodeCall.legal` for a code whose executions may exchange references
(`CodeSpec.LegalX`). -/
theorem CodeCall.legalX {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ : AllocView} {rd₀ : ByteReader}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.LegalX E l V₀ rd₀)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    spec.LegalX E l V₀ rd₀ := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  have hWg : (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] :=
    hW'.mono rfl rfl (fun c hc => hc.mono_roots fun q hq => hq.imp id fun h => .inl (hsub q h))
      (fun _ h => by cases h) fun _ h => by cases h
  have hlive : ∀ q, 0 < argRefs l q ∨ spec.globals q → V₀.heap.Live q := fun q hq => by
    have hpos : 0 < ext q + argRefs (l ++ rest) q := by
      rw [argRefs_append]
      rcases hq with hq | hq
      · omega
      · have := hG q (hsub q hq); omega
    exact hC.live hpos
  have hup : ∀ {c}, (CallState.entry l V₀ rd₀).Reads spec.globals c →
      (CallState.entry (l ++ rest) V₀ rd₀).Reads R c := fun hc =>
    entry_reads_frame.mp (hc.mono_roots fun q hq => hq.imp id fun h => .inl (hsub q h))
  have hlive' : ∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c :=
    fun c hc => by
      cases hc with
      | root hq => exact hlive c hq
      | edge hb hob hm =>
        obtain ⟨-, ow, how, -⟩ := hC.refs_live_reads hG hR (hup hb) hob _ hm
        have how : V₀.heap c = some ow := how
        simp [LeanHeap.Live, how]
  have hown : ∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1 := fun c o ho h1 => by
    by_cases hpos : 0 < argRefs l c
    · have ha : 0 < (CallState.entry (l ++ rest) V₀ rd₀).held c := by
        show 0 < argRefs (l ++ rest) c; rw [argRefs_append]; omega
      obtain ⟨hst, -⟩ := hC.exclusiveOK hB hR ha ho h1
      have hta : (rcKind o.1.rc).logical.isSome := by rw [h1]; decide
      have hst' := hC.skips.staleOnly ho hta hst
      have h1' := (hC.inv.exclusive (own := fun q => ext q + argRefs (l ++ rest) q)
        (fun _ => Nat.le_refl _)
        (show 1 ≤ ext c + argRefs (l ++ rest) c by rw [argRefs_append]; omega) hst' ho h1).2.2.1
      have h1' : ext c + argRefs (l ++ rest) c = 1 := h1'
      rw [argRefs_append] at h1'; omega
    · omega
  exact hL hlive' hown hWg

/-- `CodeCall.post_events` for a code whose executions may exchange
references (`SCallPostX`). -/
theorem CodeCall.post_eventsX {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.LegalX E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    ∃ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) ∧
      SCallPostX E spec.globals spec.policy l V₀ rd₀ io (.ok (g, V₂, rd₂)) := by
  obtain ⟨io, hx⟩ := hpost
  exact ⟨io, hx, (CodeCall.legalX hW hsub hL hG hB hC hR io _ hx).1⟩

/-- **A closure's code's return, as a call obeying the rules**: from an
application's state on `l ++ rest` over the invariant, with the premise
and the layout, the code's legality at the layout of its entry on `l`
(`CodeSpecs.LegalLaid`'s premises, discharged here) gives, for the
return `spec.Post` admits, an execution the spec admits to it whose run
is legal (`CallPost`).

The operations-only case (`CodeSpec.OpsOnly`, a permanent premise: every
execution the code admits is operations alone, no mark) of `CodeCall.post_events`,
whose run records no resets. -/
theorem CodeCall.post {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hops : spec.OpsOnly) :
    ∃ obs : CallObs, spec.Exec l V₀ rd₀ obs.toI (.ok (g, V₂, rd₂)) ∧
      CallPost E spec.globals spec.policy l V₀ rd₀ obs (.ok (g, V₂, rd₂)) := by
  obtain ⟨io, hx, hcp⟩ := CodeCall.post_events hW hsub hL hpost hG hB hC hR
  obtain ⟨obs, rfl⟩ := hops _ _ _ _ _ hx
  exact ⟨obs, hx, hcp.callPost⟩

/-- **A closure's code called over the global invariant**, from an
application's state on `l ++ rest`: the code runs on `l`, its legality
asked at the layout of its entry (`CallState.ReadsLaid` for its declared
globals), the tokens of `rest` among the references outside it and their
reach among its roots (so the premise covers what the application keeps
over the call), and every event of its run, an operation or one of its
own marks, meets its condition (`IRun.callGlobal_reads`); after the
return the state is on the result and `rest`, the ledger with the run's
resets `R₂` (its marks', `EventSkips`, each at an untracked count there,
`UntrackedResets`) and the skips with exactly the run's, and the premise
(on the ledger before and with the resets, `CallReads.resets`) and the
layout (`IRun.readsLaid`) hold there. -/
theorem CodeCall.globalInv_events {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀)) :
    g < addrSpace ∧
      ∃ io R₂ K₂, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) ∧
        EventSkips (CallState.entry l V₀ rd₀) io.events R₂ K₂ ∧ (spec.OpsOnly → R₂ = []) ∧
        CallGlobal ext (L ++ R₂) D (CallState.entry (g :: rest) V₂ rd₂) (K ++ K₂) ∧
        UntrackedResets V₂.heap R₂ ∧
        CallReads R B L D (CallState.entry (g :: rest) V₂ rd₂) ∧
        CallReads R B (L ++ R₂) D (CallState.entry (g :: rest) V₂ rd₂) ∧
        (CallState.entry (g :: rest) V₂ rd₂).ReadsLaid A R resv ∧
        ∀ c o, V₀.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₂.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  obtain ⟨io, hx, hcp⟩ := CodeCall.post_events hW hsub hL hpost hG hB hC hR
  obtain ⟨⟨hg, -, t, hrun, hv, hb, hheld, hraw, hresv⟩, hseq, -⟩ := hcp
  have hG₀ : ∀ q, spec.globals q → R q ∨ 0 < argRefs rest q := fun q hq => .inl (hsub q hq)
  have hR' : CallReads (fun q => R q ∨ 0 < argRefs rest q) B L D (CallState.entry l V₀ rd₀) :=
    CallReads.of_roots (t := CallState.entry l V₀ rd₀) hR rfl fun q hq => by
      show 0 < argRefs (l ++ rest) q ∨ R q
      rw [argRefs_append]
      rcases hq with hq | hq | hq
      · exact .inl (by have : 0 < argRefs l q := hq; omega)
      · exact .inr hq
      · exact .inl (by omega)
  obtain ⟨hok, R₂, K₂, hk, hCt, hRs, hRt⟩ := hrun.callGlobal_reads
    (G := fun q => R q ∨ 0 < argRefs rest q) (ext := fun q => ext q + argRefs rest q) hG₀
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hseq hR' (R := []) (by simpa using hC.frame_out)
    (UntrackedResets.nil _)
  simp only [List.nil_append] at hCt hRs
  have hWt := hrun.readsLaid hG₀ hseq hok (Rs := []) (by simpa using hC.frame_out)
    (UntrackedResets.nil _) hW'
  have hkt := hrun.keepsUntracked_reads (R := fun q => R q ∨ 0 < argRefs rest q)
    (ext := fun q => ext q + argRefs rest q) hG₀
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hseq hR' (Rs := []) (by simpa using hC.frame_out)
    (UntrackedResets.nil _)
  obtain ⟨tv, tb, th, traw, tresv⟩ := t
  simp only at hv hb hheld hraw hresv
  subst hv hb hheld hraw hresv
  have hRg : CallReads R B L D (CallState.entry (g :: rest) tv tb) :=
    hRt.of_roots rfl fun q hq => result_roots_frame hq
  have hk₀ : spec.OpsOnly → R₂ = [] := fun hops => by
    obtain ⟨obs, rfl⟩ := hops _ _ _ _ _ hx
    exact (EventSkips.traceSkips_own hk).1
  refine ⟨hg, io, R₂, K₂, hx, hk, hk₀, CallGlobal.entry (hCt.inv.congr_held fun q => ?_) hCt.skips hCt.objs,
    hRs, hRg, hRg.resets hRs,
    hWt.mono rfl rfl (fun c hc => hc.mono_roots fun q hq => result_roots_frame hq)
      (fun _ h => by cases h) fun b hb => hWt.reserved b hb, hkt⟩
  show ext q + argRefs rest q + resultRefs g q = ext q + argRefs (g :: rest) q
  rw [show g :: rest = [g] ++ rest from rfl, argRefs_append, argRefs_singleton]; omega

/-- **A closure's code called over the global invariant**, from an
application's state on `l ++ rest`: the code runs on `l`, its legality
asked at the layout of its entry (`CallState.ReadsLaid` for its declared
globals), the tokens of `rest` among the references outside it and their
reach among its roots (so the premise covers what the application keeps
over the call), and every step of its run meets its operation's
condition (`LegalRun.callGlobal_reads`); after the return the state is
on the result and `rest`, with exactly the run's skips (`TraceSkips`
along an execution the spec admits), and the premise and the layout
(`LegalRun.readsLaid`) hold there.

The operations-only case (`CodeSpec.OpsOnly`, a permanent premise: every
execution the code admits is operations alone, no mark) of `CodeCall.globalInv_events`,
whose run records no resets. -/
theorem CodeCall.globalInv {E : RuntimeEnv A} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hops : spec.OpsOnly) :
    g < addrSpace ∧
      ∃ (obs : CallObs) (K₂ : List InFlight), spec.Exec l V₀ rd₀ obs.toI (.ok (g, V₂, rd₂)) ∧
        TraceSkips (CallState.entry l V₀ rd₀) obs.states K₂ ∧
        CallGlobal ext L D (CallState.entry (g :: rest) V₂ rd₂) (K ++ K₂) ∧
        CallReads R B L D (CallState.entry (g :: rest) V₂ rd₂) ∧
        (CallState.entry (g :: rest) V₂ rd₂).ReadsLaid A R resv := by
  obtain ⟨hg, io, R₂, K₂, hx, hk, hz, hC₂, -, hR₂, -, hW₂, -⟩ :=
    CodeCall.globalInv_events hW hsub hL hpost hG hB hC hR
  obtain ⟨obs, rfl⟩ := hops _ _ _ _ _ hx
  obtain ⟨-, hT⟩ := EventSkips.traceSkips_own (tr := obs.states) hk
  obtain rfl := hz hops
  exact ⟨hg, obs, K₂, hx, hT, by simpa only [List.append_nil] using hC₂, hR₂, hW₂⟩

end Code


/-! ## Token arithmetic -/

theorem argRefs_cons_obj {f : Nat} (hf : ¬ IsScalar f) (l : List Nat) (q : Nat) :
    argRefs (f :: l) q = argRefs l q + single f q := by
  rw [show f :: l = [f] ++ l from rfl, argRefs_append, argRefs_singleton]
  simp only [resultRefs, single, hf, not_false_eq_true, and_true]
  omega

theorem argRefs_cons_scalar {f : Nat} (hf : IsScalar f) (l : List Nat) (q : Nat) :
    argRefs (f :: l) q = argRefs l q := by
  rw [show f :: l = [f] ++ l from rfl, argRefs_append, argRefs_singleton]
  simp [resultRefs, hf]

theorem filter_count_argRefs (l : List Nat) (q : Nat) :
    (l.filter fun w => !decide (IsScalar w)).count q = argRefs l q := by
  by_cases hq : IsScalar q
  · simp only [argRefs, hq, ite_true]
    exact List.count_eq_zero.mpr fun hm => by simp [List.mem_filter, hq] at hm
  · simp only [argRefs, hq, ite_false]; rw [List.count_filter (by simp [hq])]

/-- The tokens after a release: the closure's, less `f`'s, with its
fixed arguments'. -/
theorem argRefs_release_held {f fn ar : Nat} {fixed : List Nat} (hf : ¬ IsScalar f)
    (args : List Nat) (e : Nat → Nat) (q : Nat) :
    e q + argRefs (f :: args) q + (ObjBody.closure fn ar fixed).refs.count q - single f q =
      e q + argRefs (fixed ++ args) q := by
  have h := argRefs_release (fn := fn) (ar := ar) (fixed := fixed) hf args q
  rw [argRefs_cons_obj hf] at h ⊢
  simp only [single] at h ⊢
  omega

theorem DropLedgerOK.of_back {L : List InFlight} {H H' : LeanHeap} {a : Nat}
    (h : DropLedgerOK L H a) (hb : ∀ c, DropExhausts H' a c → DropExhausts H a c) :
    DropLedgerOK L H' a :=
  fun x hx c hc => h x hx c (hb c hc)

/-- What an application's state reads: the closure's fixed arguments,
through it, and the arguments. -/
theorem entry_reads_closure {R : Nat → Prop} {f : Nat} {args : List Nat} {V : AllocView}
    {rd : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat} (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) {q : Nat}
    (hq : 0 < argRefs (fixed ++ args) q) : (CallState.entry (f :: args) V rd).Reads R q := by
  rw [argRefs_append] at hq
  by_cases h1 : 0 < argRefs fixed q
  · rw [← closure_refs_argRefs fn ar] at h1
    exact .edge (.root (.inl (argRefs_pos List.mem_cons_self hp))) ho (List.count_pos_iff.mp h1)
  · refine .root (.inl ?_)
    show 0 < argRefs (f :: args) q
    rw [argRefs_cons_obj hp]; omega

/-- Keeping the objects at untracked counts so composes. -/
theorem untracked_keep_trans {H₁ H₂ H₃ : LeanHeap}
    (h₁ : ∀ c o, H₁ c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H₂ c = some o' ∧ (rcKind o'.1.rc).logical = none)
    (h₂ : ∀ c o, H₂ c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H₃ c = some o' ∧ (rcKind o'.1.rc).logical = none) :
    ∀ c o, H₁ c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H₃ c = some o' ∧ (rcKind o'.1.rc).logical = none := fun c o hc hu => by
  obtain ⟨o₂, hc₂, hu₂⟩ := h₁ c o hc hu
  exact h₂ c o₂ hc₂ hu₂

/-! ## The arms from an application's state -/

section ArmsCall

variable {E : RuntimeEnv A} {R Q : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat} {resv : List (Nat × Nat)}

/-- **A tagged scalar's arm**: `DecEach` of the arguments
(`DecEach.globalInv_reads`), each drop's condition from the premise. -/
theorem DecEach.callGlobal {f : Nat} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hB : ∀ q, B q ≤ ext q) (hp : IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hd : DecEach args V rd V' rd') :
    ∃ K₂, CallGlobal ext L D (CallState.entry [f] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [f] V' rd') ∧
      (CallState.entry [f] V' rd').ReadsLaid A R resv := by
  obtain ⟨K₂, -, -, hK₂, hG₂, hkk⟩ := DecEach.globalInv_reads (V := V) (B := B) hC.inv hC.skips
    (fun c => by have := hB c; show B c + _ ≤ ext c + argRefs (f :: args) c
                 rw [argRefs_cons_scalar hp]; omega)
    hR.edgeBacked (hR.forDrops fun c hc => Reachable.mono_roots (fun q hq => .inl (by
          show 0 < argRefs (f :: args) q
          rw [argRefs_cons_scalar hp]; exact argRefs_pos hq.1 hq.2)) hc) hd
  have h0 : ∀ q, argRefs [f] q = 0 := fun q => by rw [argRefs_cons_scalar hp]; simp [argRefs]
  have hroot : ∀ q, 0 < argRefs [f] q ∨ R q → (CallState.entry (f :: args) V rd).Reads R q :=
    fun q hq => hq.elim (fun h => absurd h (by rw [h0]; omega)) fun h => .root (.inr h)
  have hW' : (CallState.entry [f] V' rd').ReadsLaid A R resv :=
    hW.entry_keeps (fun _ _ hV => hV.decEach hd) hroot (DecEach.keepsBodies hd)
      (DecEach.keepsStorage hd) fun b _ hb => by rw [DecEach.pending hd]; exact hb
  refine ⟨K₂, CallGlobal.entry_laid hW' (hG₂.congr_held fun q => ?_) hK₂
    (DecEach.rcRange hd fun c o h => (hC.objs c o h).1),
    CallReads.next_keeps hC.inv.1 hR hroot (DecEach.keepsBodies hd) hkk, hW'⟩
  show ext q + argRefs (f :: args) q - argRefs args q = ext q + argRefs [f] q
  rw [argRefs_cons_scalar hp, h0]; omega

/-- **A release from an application's state** (`ReleaseClosure`, the
saturated and `lean_apply_m`'s arms): an entry state on the fixed
arguments and the arguments, over the invariant, the premise and the
layout holding there; the release's conditions from the premise
(`CallGlobal.closureOK`). -/
theorem ReleaseClosure.callGlobal {f : Nat} {args : List Nat} {V V₁ : AllocView}
    {rd rd₁ : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hr : ReleaseClosure f V rd V₁ rd₁) :
    ∃ K₂, CallGlobal ext L D (CallState.entry (fixed ++ args) V₁ rd₁) (K ++ K₂) ∧
      CallReads R B L D (CallState.entry (fixed ++ args) V₁ rd₁) ∧
      (CallState.entry (fixed ++ args) V₁ rd₁).ReadsLaid A R resv := by
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  obtain ⟨hex, hlive, hdl⟩ := hC.closureOK hG hB hR (f := f) hf
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨o, ho', K₂, hK₂, hG₂⟩ := ReleaseClosure.globalInv_skips (V := V) hC.inv hC.skips hrange
    (show 1 ≤ ext f + argRefs (f :: args) f by omega) hex
    (fun o ho' _ => ⟨hlive o ho', hdl.of_back fun c h => h.of_incEach hrange⟩) hr
  rw [ho] at ho'; cases ho'
  have hroot : ∀ q, 0 < argRefs (fixed ++ args) q ∨ R q →
      (CallState.entry (f :: args) V rd).Reads R q :=
    fun q hq => hq.elim (fun h => entry_reads_closure hp ho h) fun h => .root (.inr h)
  have hW₁ : (CallState.entry (fixed ++ args) V₁ rd₁).ReadsLaid A R resv :=
    hW.entry_keeps (fun _ _ hV => hV.releaseClosure hr) hroot
      (ReleaseClosure.keepsBodies hr hrange) hr.keepsStorage
      fun b _ hb => by rw [hr.pending]; exact hb
  refine ⟨K₂, CallGlobal.entry_laid hW₁ (hG₂.congr_held fun q => ?_) hK₂ (hr.rcRange hrange),
    CallReads.next_keeps hC.inv.1 hR hroot (ReleaseClosure.keepsBodies hr hrange)
      (fun c o hk ho => hr.keeps hrange ho (hC.premise_not_exhausts hB hR hf hk)), hW₁⟩
  exact argRefs_release_held hp args ext q

/-- **`fix_args` from an application's state**: an entry state on the
fresh closure, over the invariant, the premise and the layout holding
there. The fresh closure's references are the old one's fixed arguments
and the arguments, all of which the state read; it is allocator-backed,
at a packable address when the environment's fresh blocks are
(`FixArgs.packable`). With the objects at untracked counts kept at
untracked counts, what `ApplyAux.callGlobal_events` composes;
`FixArgs.callGlobal` is the merged statement. -/
theorem FixArgs.callGlobal_keeps {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hpk : E.Packable)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv ∧
      ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
        ∃ o', V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  obtain ⟨hex, hlive, hdl⟩ := hC.closureOK hG hB hR (f := f) hf
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  have hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent := fun c o h => (hW.ok h).2
  have h₀ := h
  obtain ⟨hdr, fn, ar, fixed, ho, hfr, rd₁, -, -, hrel⟩ := h₀
  have hrn : V.heap r = none := hfr.heap_none hext
  have hrf : f ≠ r := fun e => by rw [e, hrn] at ho; cases ho
  have hrs : ¬ IsScalar r := fun hs => by
    have := hfr.2.2.1.2.1; unfold IsScalar at hs; omega
  let obj := fixArgsObj fn ar (fixed ++ args)
  have hrange₁ : ∀ c o, (V.heap.set r obj) c = some o → RcRange o.1.rc :=
    LeanHeap.set_rcRange hrange (by simp only [obj, fixArgsObj]; exact ⟨by decide, by decide⟩)
  have hsh : ∀ hdr' fn' ar' fixed', V.heap f = some (hdr', .closure fn' ar' fixed') → hdr'.rc ≠ 1 →
      (∀ w ∈ (ObjBody.closure fn' ar' fixed').refs,
        w ∉ D ∧ ∃ ow, V.heap w = some ow ∧ RcRange ow.1.rc) ∧
      DropLedgerOK (L ++ K)
        ((V.heap.set r (fixArgsObj fn' ar' (fixed' ++ args))).incEach
          (ObjBody.closure fn' ar' fixed').refs) f := by
    intro hdr' fn' ar' fixed' ho' _
    rw [ho] at ho'; cases ho'
    refine ⟨hlive _ ho, hdl.of_back fun c hc => ?_⟩
    have h1 := DropExhausts.of_incEach hrange₁ hc
    refine (dropExhausts_set_fresh (show obj.1.rc = 1 from rfl) hrf
      (fun c oc hE hoc hm => ?_) h1).2
    have hc : (CallState.entry (f :: args) V rd).Reads R c :=
      Reachable.mono_roots (fun q e => .inl (by subst e; exact hf)) hE.reachable
    obtain ⟨-, ow, how, -⟩ := hC.refs_live_reads hG hR hc hoc r hm
    have how : V.heap r = some ow := how
    rw [hrn] at how; cases how
  obtain ⟨-, K₂, hK₂, hG₂⟩ := FixArgs.globalInv_skips (V := V) hC.inv hC.skips hrange hext
    (fun c => by
      show _ ≤ ext c + argRefs (f :: args) c
      rw [filter_count_argRefs, argRefs_cons_obj hp]; omega) hex hsh h
  have hkb : KeepsBodies (V.heap.set r obj) V'.heap :=
    ReleaseClosure.keepsBodies (V := V.addObj r obj) hrel hrange₁
  have hroot : ∀ q, 0 < argRefs [r] q ∨ R q →
      (CallState.entry (f :: args) V rd).Reads R q ∨ V.heap q = none := fun q hq => by
    rcases hq with hq | hq
    · have hq : 0 < argRefs [r] q := hq
      rw [argRefs_singleton] at hq
      by_cases e : q = r
      · subst e; exact .inr hrn
      · simp [resultRefs, e] at hq
    · exact .inl (.root (.inr hq))
  have hbody : ∀ b ob', V'.heap b = some ob' → (∃ ob, V.heap b = some ob ∧ ob'.2 = ob.2) ∨
      ∀ c ∈ ob'.2.refs, (CallState.entry (f :: args) V rd).Reads R c := fun b ob' hb => by
    obtain ⟨ob, hob, he⟩ := hkb.1 b ob' hb
    by_cases e : b = r
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hob; subst hob
      refine .inr fun c hc => ?_
      rw [he] at hc
      change c ∈ (fixArgsObj fn ar (fixed ++ args)).2.refs at hc
      rw [fixArgsObj_refs] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact .edge (.root (.inl hf)) ho hc
      · obtain ⟨hm, hs⟩ := List.mem_filter.mp hc
        refine .root (.inl ?_)
        show 0 < argRefs (f :: args) c
        rw [argRefs_cons_obj hp]
        have := argRefs_pos hm (by simpa using hs)
        omega
    · simp only [LeanHeap.set, e, ite_false] at hob
      exact .inl ⟨ob, hob, he⟩
  have hks : KeepsStorage V V' := by
    refine KeepsStorage.trans (V₂ := V.addObj r obj) (fun c o o' ho ho' => ?_)
      (hrel.keepsStorage) hkb
    have e : c ≠ r := fun e => by rw [e, hrn] at ho; cases ho
    simp only [AllocView.addObj, LeanHeap.set, e, ite_false, ho, Option.some.injEq] at ho'
    subst ho'
    exact ⟨rfl, fun _ hn => List.mem_cons_of_mem _ hn⟩
  have hW' : (CallState.entry [r] V' rd').ReadsLaid A R resv := by
    refine hW.entry_of (fun _ _ hV => hV.fixArgs h) hroot hbody (fun c o' hn ho' _ => ?_)
      (DropStorage.surv_of (s := CallState.entry (f :: args) V rd) (t := CallState.entry [r] V' rd')
        (fun c o o' ho ho' => ?_) fun c o hc hu => ?_)
      fun b _ hb => by rw [FixArgs.pending h]; exact hb
    · obtain ⟨ob, hob, he⟩ := hkb.1 c o' ho'
      have e : c = r := by
        by_cases e : c = r
        · exact e
        · simp only [LeanHeap.set, e, ite_false] at hob; rw [hn] at hob; cases hob
      subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hob; subst hob
      obtain ⟨hext', hblk⟩ := hrel.keepsStorage c obj o'
        (by simp only [AllocView.addObj, LeanHeap.set, ite_true]; rfl) ho'
      refine ⟨AllocBacked.of_extent ?_, FixArgs.packable hpk h⟩
      rw [hext']; exact hblk _ List.mem_cons_self
    · have ho : V.heap c = some o := ho
      obtain ⟨ob, hob, hb⟩ := hkb.1 c o' ho'
      have e : c ≠ r := fun e => by rw [e, hrn] at ho; cases ho
      simp only [LeanHeap.set, e, ite_false, ho, Option.some.injEq] at hob; subst hob
      exact ⟨hb, hks c _ o' ho ho'⟩
    · have hc : V.heap c = some o := hc
      have e : c ≠ r := fun e => by rw [e, hrn] at hc; cases hc
      exact hkb.2 c o (by simp [LeanHeap.set, e, hc]) hu
  refine ⟨K₂, CallGlobal.entry_laid hW' (hG₂.congr_held fun q => ?_) hK₂ (FixArgs.rcRange h hrange),
    CallReads.next_of hC.inv.1 hR hroot hbody (fun c o hc hu => ?_) (fun c o hk ho => ?_), hW',
    fun c o hc hu => ?_⟩
  · show ext q + argRefs (f :: args) q + single r q -
      (args.filter fun w => !decide (IsScalar w)).count q - single f q = ext q + argRefs [r] q
    rw [filter_count_argRefs, argRefs_cons_obj hp, argRefs_singleton]
    simp only [resultRefs, single, hrs, not_false_eq_true, and_true]
    omega
  · have hc : V.heap c = some o := hc
    have e : c ≠ r := fun e => by rw [e, hrn] at hc; cases hc
    exact hkb.2 c o (by simp [LeanHeap.set, e, hc]) hu
  · have ho : V.heap c = some o := ho
    have e : c ≠ r := fun e => by rw [e, hrn] at ho; cases ho
    refine hrel.keeps hrange₁ (c := c) (by simp [AllocView.addObj, LeanHeap.set, e, ho]) fun hE => ?_
    refine hC.premise_not_exhausts hB hR hf hk (dropExhausts_set_fresh
      (show obj.1.rc = 1 from rfl) hrf (fun c oc hE hoc hm => ?_) hE).2
    have hc : (CallState.entry (f :: args) V rd).Reads R c :=
      Reachable.mono_roots (fun q e => .inl (by subst e; exact hf)) hE.reachable
    obtain ⟨-, ow, how, -⟩ := hC.refs_live_reads hG hR hc hoc r hm
    have how : V.heap r = some ow := how
    rw [hrn] at how; cases how
  · have e : c ≠ r := fun e => by rw [e, hrn] at hc; cases hc
    exact hkb.2 c o (by simp [LeanHeap.set, e, hc]) hu

/-- **`fix_args` from an application's state**: an entry state on the
fresh closure, over the invariant, the premise and the layout holding
there (`FixArgs.callGlobal_keeps`, which also keeps the objects at
untracked counts). -/
theorem FixArgs.callGlobal {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hpk : E.Packable)
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv :=
  let ⟨K₂, hC₂, hR₂, hW₂, _⟩ := FixArgs.callGlobal_keeps hpk hG hB hW hp hC hR h
  ⟨K₂, hC₂, hR₂, hW₂⟩

/-- `apply_oversat`'s exclusive arm before the call: the closure retired
(its block reserved, `AllocView.retire`, not pending before), and the
entry state of the code on the fixed arguments and the arguments over
the invariant, with the premise and the layout. -/
theorem OverCall.entry_retire {f n k : Nat} {args : List Nat} {V V₀ : AllocView}
    {rd rd₀ : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h1 : hdr.rc = 1) (hcall : OverCall false f hdr fn ar fixed n V rd V₀ rd₀) :
    V₀ = V.retire f n ∧ rd₀ = rd ∧ (f, n) ∈ V.blocks ∧ (f, n) ∉ V.pending ∧
      CallGlobal ext L D (CallState.entry ((fixed ++ args.take k) ++ args.drop k) V₀ rd₀) K ∧
      CallReads R B L D (CallState.entry ((fixed ++ args.take k) ++ args.drop k) V₀ rd₀) ∧
      (CallState.entry ((fixed ++ args.take k) ++ args.drop k) V₀ rd₀).ReadsLaid A R resv := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨hex, hlive, -⟩ := hC.closureOK hG hB hR (f := f) hf
  have hc₀ := hcall
  simp only [OverCall, Bool.false_eq_true, h1, ↓reduceIte] at hcall
  obtain ⟨hn, -, rfl, rfl⟩ := hcall
  obtain ⟨hst, hsrc⟩ := hex _ ho h1
  have hG₀ := OverCall.globalInv_retire (V := V) hC.inv ho h1
    (show 1 ≤ ext f + argRefs (f :: args) f by omega) hst hsrc hc₀
  obtain ⟨X₀, hX₀⟩ := hW.laidOff
  have hnot : (f, n) ∉ V.pending := (hX₀.retire ho hn).2
  have hK₀ : UntrackedSkips (V.retire f n).heap K := hC.skips.keep fun c o hc hu => by
    have hc : V.heap c = some o := hc
    have e : c ≠ f := fun e => by
      rw [e, ho] at hc; cases hc; simp only [h1] at hu; exact absurd hu (by decide)
    simp [AllocView.retire, LeanHeap.erase, e, hc]
  have hkb : KeepsBodies V.heap (V.retire f n).heap :=
    KeepsBodies.erase (H := V.heap) fun o h => by
      rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide
  have hroot : ∀ q, 0 < argRefs ((fixed ++ args.take k) ++ args.drop k) q ∨ R q →
      (CallState.entry (f :: args) V rd₀).Reads R q :=
    fun q hq => hq.elim (fun h => entry_reads_closure hp ho (by rw [hsplit]; exact h))
      fun h => .root (.inr h)
  have hW₀ : (CallState.entry ((fixed ++ args.take k) ++ args.drop k) (V.retire f n) rd₀).ReadsLaid
      A R resv :=
    hW.entry_keeps (fun _ _ hV => (hV.retire ho hn).1) hroot hkb (KeepsStorage.erase rfl rfl)
      fun b _ hb => List.mem_cons_of_mem _ hb
  have hC₀ : CallGlobal ext L D
      (CallState.entry ((fixed ++ args.take k) ++ args.drop k) (V.retire f n) rd₀) K :=
    CallGlobal.entry_laid hW₀ (hG₀.congr_held fun q => by
      rw [← hsplit]; exact argRefs_release_held hp args ext q) hK₀
      (LeanHeap.erase_rcRange hrange)
  have hR₀ : CallReads R B L D
      (CallState.entry ((fixed ++ args.take k) ++ args.drop k) (V.retire f n) rd₀) :=
    CallReads.next_keeps hC.inv.1 hR hroot hkb fun c o hk hc => by
      have e : c ≠ f := fun e => hC.premise_not_exhausts hB hR hf hk
        (by rw [e]; exact DropExhausts.of_rc_one ho h1)
      have hc : V.heap c = some o := hc
      exact ⟨o, show (V.retire f n).heap c = some o by
        simp [AllocView.retire, LeanHeap.erase, e, hc], rfl⟩
  exact ⟨rfl, rfl, hn, hnot, hC₀, hR₀, hW₀⟩

/-- `apply_oversat`'s shared arm before the call: the fixed arguments
incremented (`IncEach`), the closure kept, and the entry state of the
code on the fixed arguments, the arguments it takes, the closure and
the rest, over the invariant with the increments' skips, with the
premise and the layout. -/
theorem OverCall.entry_shared {f n k : Nat} {args : List Nat} {V V₀ : AllocView}
    {rd rd₀ : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h1 : hdr.rc ≠ 1) (hcall : OverCall false f hdr fn ar fixed n V rd V₀ rd₀) :
    IncEach (ObjBody.closure fn ar fixed).refs V rd V₀ rd₀ ∧ ∃ L₃,
      CallGlobal ext L D (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀)
        (K ++ L₃) ∧
      CallReads R B L D (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀) ∧
      (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀).ReadsLaid A R resv := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨hex, hlive, -⟩ := hC.closureOK hG hB hR (f := f) hf
  have hc₀ := hcall
  simp only [OverCall, Bool.false_eq_true, h1, ↓reduceIte] at hcall
  have hH : V₀.heap = V.heap.incEach (ObjBody.closure fn ar fixed).refs := by
    rw [hcall.1]; rfl
  obtain ⟨L₃, hI₃, hG₀⟩ := OverCall.globalInv_shared (V := V) hC.inv h1 (hlive _ ho) hc₀
  have hcount : ∀ q, argRefs (f :: args) q + (ObjBody.closure fn ar fixed).refs.count q =
      argRefs ((fixed ++ args.take k) ++ f :: args.drop k) q := fun q => by
    rw [argRefs_append, argRefs_cons_obj hp, argRefs_cons_obj hp, closure_refs_argRefs,
      argRefs_append]
    have := argRefs_append (args.take k) (args.drop k) q
    rw [List.take_append_drop] at this
    omega
  have hK₀ : UntrackedSkips V₀.heap (K ++ L₃) := by
    rw [hH]; exact (hC.skips.incEach hrange _).append (hI₃.untracked hrange)
  have hroot : ∀ q, 0 < argRefs ((fixed ++ args.take k) ++ f :: args.drop k) q ∨ R q →
      (CallState.entry (f :: args) V rd).Reads R q :=
    fun q hq => hq.elim (fun h => by
        have h : 0 < argRefs ((fixed ++ args.take k) ++ f :: args.drop k) q := h
        rw [← hcount] at h
        by_cases e : q = f
        · subst e; exact .root (.inl hf)
        · refine entry_reads_closure hp ho ?_
          have := argRefs_release_held (fn := fn) (ar := ar) (fixed := fixed)
            (e := fun _ => 0) hp args q
          simp only [single, e, ite_false] at this; omega)
      fun h => .root (.inr h)
  have hkb : KeepsBodies V.heap V₀.heap := by rw [hH]; exact KeepsBodies.incEach hrange _
  have hW₀ : (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀).ReadsLaid
      A R resv :=
    hW.entry_keeps (fun _ _ hV => hV.incEach hcall) hroot hkb hcall.keepsStorage
      fun b _ hb => by rw [hcall.pending]; exact hb
  have hC₀ : CallGlobal ext L D
      (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀) (K ++ L₃) :=
    CallGlobal.entry_laid hW₀ (by
      rw [← List.append_assoc]
      exact hG₀.congr_held fun q => by
        show ext q + argRefs (f :: args) q + _ = _
        rw [Nat.add_assoc, hcount]) hK₀ (hcall.rcRange hrange)
  have hR₀ : CallReads R B L D
      (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀) :=
    CallReads.next_keeps hC.inv.1 hR hroot hkb fun c o _ hc => by
      have hc : V.heap c = some o := hc
      exact ⟨({ o.1 with rc := incIter o.1.rc ((ObjBody.closure fn ar fixed).refs.count c) }, o.2),
        show V₀.heap c = _ by rw [hH]; simp [LeanHeap.incEach, hc], rfl⟩
  exact ⟨hcall, L₃, hC₀, hR₀, hW₀⟩

/-- **An over-application's first call from an application's state**,
in either arm (`OverCall`, the code's run, `OverReturn`): an entry state
on the code's result and the arguments left, over the invariant, the
premise and the layout holding there. `lean_apply_m` releases the closure
first (`ReleaseClosure.callGlobal`); `apply_oversat` retires an exclusive
one for the call (`AllocView.LaidOff.retire`) and frees its block after
it, or keeps a shared one over the call, its fixed arguments retained,
and drops it after it, the drop's condition from the premise at the
return. -/
theorem OverCall.callGlobal_events {rf : Bool} {f g n k : Nat} {args : List Nat}
    {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {spec : CodeSpec}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → R q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : (∀ c, (CallState.entry (fixed ++ args.take k) V₀ rd₀).Reads spec.globals c →
        V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs (fixed ++ args.take k) c ≤ 1) →
      (CallState.entry (fixed ++ args.take k) V₀ rd₀).ReadsLaid A spec.globals [] →
      spec.Legal E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃) :
    g < addrSpace ∧
      ∃ R₂ K₂, UntrackedResets V₃.heap R₂ ∧ (spec.OpsOnly → R₂ = []) ∧
        CallGlobal ext (L ++ R₂) D (CallState.entry (g :: args.drop k) V₃ rd₃) (K ++ K₂) ∧
        CallReads R B (L ++ R₂) D (CallState.entry (g :: args.drop k) V₃ rd₃) ∧
        (CallState.entry (g :: args.drop k) V₃ rd₃).ReadsLaid A R resv ∧
        ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₃.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨hex, hlive, -⟩ := hC.closureOK hG hB hR (f := f) hf
  have hc₀ := hcall
  have hr₀ := hret
  cases rf with
  | true =>
    simp only [OverCall, ite_true] at hcall
    simp only [OverReturn, ite_true] at hret
    obtain ⟨rfl, rfl⟩ := hret
    obtain ⟨K₁, hC₀, hR₀, hW₀⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR hcall
    rw [hsplit] at hC₀ hR₀ hW₀
    obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, -, hR₂, hW₂, hk₂⟩ :=
      CodeCall.globalInv_events hW₀ hsub hL hpost hG hB hC₀ hR₀
    exact ⟨hg, R₂, K₁ ++ K₂, hU₂, hz₂, by rwa [List.append_assoc] at hC₂, hR₂, hW₂,
      untracked_keep_trans (ReleaseClosure.keepsBodies hcall hrange).2 hk₂⟩
  | false =>
    simp only [OverCall, OverReturn, Bool.false_eq_true, ite_false] at hcall hret
    by_cases h1 : hdr.rc = 1
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨rfl, rfl, hn, hnot, hC₀, hR₀, hW₀⟩ :=
        OverCall.entry_retire (k := k) hG hB hW hp ho hC hR h1 hc₀
      obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, -, hR₂, hW₂, hk₂⟩ :=
        CodeCall.globalInv_events hW₀ hsub hL hpost hG hB hC₀ hR₀
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', (V.retire f n).heap c = some o' ∧ (rcKind o'.1.rc).logical = none :=
        (KeepsBodies.erase (H := V.heap) fun o h => by
          rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide).2
      have hG₃ := OverReturn.globalInv_retired hC₂.inv h1 hr₀
      obtain ⟨hmem, -, rfl, hw⟩ := hret
      have hW₃ : (CallState.entry (g :: args.drop k) { V₂ with pending := V₂.pending.erase (f, n) }
          rd₃).ReadsLaid A R resv :=
        hW₂.entry_keeps (fun _ _ hV => hV.freePending hmem hw) (fun q hq => .root hq)
          (KeepsBodies.refl _) (KeepsStorage.refl _) fun b hb hb₂ => by
            have hne : b ≠ (f, n) := fun e => hnot (e ▸ (hW.reserved b hb).1)
            exact (List.mem_erase_of_ne hne).mpr hb₂
      exact ⟨hg, R₂, K₂, hU₂, hz₂, CallGlobal.entry hG₃ hC₂.skips hC₂.objs,
        hR₂.congr rfl rfl, hW₃, untracked_keep_trans hk₀ hk₂⟩
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨hi, L₃, hC₀, hR₀, hW₀⟩ := OverCall.entry_shared (k := k) hG hB hW hp ho hC hR h1 hc₀
      obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, -, hR₂, hW₂, hk₂⟩ :=
        CodeCall.globalInv_events hW₀ hsub hL hpost hG hB hC₀ hR₀
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₀.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
        rw [hi.1]; exact (KeepsBodies.incEach hrange _).2
      have hf₂ : 0 < argRefs (g :: f :: args.drop k) f := argRefs_pos (by simp) hp
      obtain ⟨-, -, hdl₂⟩ := hC₂.closureOK hG hB hR₂ (f := f) hf₂
      obtain ⟨L₄, hD₄, hG₃⟩ := OverReturn.globalInv_shared (V := V₂) hC₂.inv h1
        (show 1 ≤ ext f + argRefs (g :: f :: args.drop k) f by omega) hdl₂ hr₀
      have hcount₂ : ∀ q, argRefs (g :: f :: args.drop k) q - single f q =
          argRefs (g :: args.drop k) q := fun q => by
        rw [show g :: f :: args.drop k = [g] ++ f :: args.drop k from rfl,
          show g :: args.drop k = [g] ++ args.drop k from rfl, argRefs_append, argRefs_append,
          argRefs_cons_obj hp]
        omega
      have hK₃ : UntrackedSkips V₃.heap ((K ++ L₃ ++ K₂) ++ L₄) :=
        (hC₂.skips.keep fun c o hc hu => hret.keep_untracked hc hu).append
          (hret.skips_untracked hD₄)
      have hroot₃ : ∀ q, 0 < argRefs (g :: args.drop k) q ∨ R q →
          (CallState.entry (g :: f :: args.drop k) V₂ rd₂).Reads R q :=
        fun q hq => hq.elim (fun h => .root (.inl (by
            show 0 < argRefs (g :: f :: args.drop k) q
            have h : 0 < argRefs (g :: args.drop k) q := h
            rw [← hcount₂] at h; omega)))
          fun h => .root (.inr h)
      have hW₃ : (CallState.entry (g :: args.drop k) V₃ rd₃).ReadsLaid A R resv :=
        hW₂.entry_keeps (fun _ _ hV => hV.drop hret) hroot₃ hret.keepsBodies hret.keepsStorage
          fun b _ hb => by rw [hret.pending]; exact hb
      refine ⟨hg, R₂, L₃ ++ K₂ ++ L₄, hU₂.mono fun c o hc hu => ⟨o, hret.keep_untracked hc hu, hu⟩, hz₂,
        CallGlobal.entry_laid hW₃ ?_ ?_
        (hret.rcRange fun c o h => (hC₂.objs c o h).1),
        CallReads.next_keeps hC₂.inv.1 hR₂ hroot₃ hret.keepsBodies fun c o hk ho =>
          hret.keeps_body ho (hC₂.premise_not_exhausts hB hR₂ hf₂ hk), hW₃,
        untracked_keep_trans hk₀ (untracked_keep_trans hk₂ fun c o hc hu => ⟨o, hret.keep_untracked hc hu, hu⟩)⟩
      · have := hG₃.congr_held (held' := fun q => ext q + argRefs (g :: args.drop k) q) fun q => by
          show ext q + argRefs (g :: f :: args.drop k) q - single f q = _
          have : single f q ≤ argRefs (g :: f :: args.drop k) q := by
            by_cases e : q = f
            · subst e; rw [single_self]; exact hf₂
            · rw [single_ne e]; exact Nat.zero_le _
          rw [← hcount₂]; omega
        simpa only [List.append_assoc] using this
      · simpa only [List.append_assoc] using hK₃

/-- **An over-application's first call from an application's state**,
in either arm (`OverCall`, the code's run, `OverReturn`): an entry state
on the code's result and the arguments left, over the invariant, the
premise and the layout holding there. `lean_apply_m` releases the closure
first (`ReleaseClosure.callGlobal`); `apply_oversat` retires an exclusive
one for the call (`AllocView.LaidOff.retire`) and frees its block after
it, or keeps a shared one over the call, its fixed arguments retained,
and drops it after it, the drop's condition from the premise at the
return.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `OverCall.callGlobal_events`
records the resets. -/
theorem OverCall.callGlobal {rf : Bool} {f g n k : Nat} {args : List Nat}
    {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {spec : CodeSpec}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → R q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : (∀ c, (CallState.entry (fixed ++ args.take k) V₀ rd₀).Reads spec.globals c →
        V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs (fixed ++ args.take k) c ≤ 1) →
      (CallState.entry (fixed ++ args.take k) V₀ rd₀).ReadsLaid A spec.globals [] →
      spec.Legal E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃) :
    g < addrSpace ∧
      ∃ K₂, CallGlobal ext L D (CallState.entry (g :: args.drop k) V₃ rd₃) (K ++ K₂) ∧
        CallReads R B L D (CallState.entry (g :: args.drop k) V₃ rd₃) ∧
        (CallState.entry (g :: args.drop k) V₃ rd₃).ReadsLaid A R resv := by
  obtain ⟨hg, R₂, K₂, hU₂, -, hC₂, hR₂, hW₂, -⟩ :=
    OverCall.callGlobal_events hG hB hW hp ho hC hR hsub hcall hL hpost hret
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨hg, K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂⟩

/-- **Application over the global invariant**: every return of an
application, through each arm of `apply.cpp` and at every depth of
over-application, from a state over the invariant on the closure and
the arguments (`CallGlobal`) with the premise (`CallReads`) and the
layout of what it reads (`CallState.ReadsLaid`), every callee legal at
the layout of its entry (`CodeSpecs.LegalLaid`) and declaring only
globals among the roots `R`, is a state over the invariant on the
result, the premise and the layout holding there. No count is asked to
be exact: an object may have more edges than its count, `stale` ones
(the invariant's ledger), and the bytes of an object the call does not
read need not encode it. The ledger gains the codes' marks' resets
`R₂`, each at an untracked count after the application
(`UntrackedResets`; a callee's mark records a `reset` entry where it
resets a count, `markMtResets`, and the correction is nonzero,
`MarkResets`; none where the accounting already sums to `0x70000000`: an
object at a count `n` the mark sets to `LEAN_RC_STICKY` other than
`0x70000000`, say; one at an ordinary count `3`, marked `-3`, keeps its
raw count and needs none), and some skips `K₂`, each at an untracked count after the
application (`CallGlobal.skips`): this states that the invariant is
kept, not which resets and skips the application records (each code's
run's are exact, `CodeCall.globalInv_events`). The premise holds on the ledger
with the resets (`CallReads.resets`), the one the next code call runs
over. Every object at an untracked count keeps an untracked count. The
result is the closure word (a tagged scalar's arm) or below `addrSpace`. -/
theorem ApplyAux.callGlobal_events {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ (fuel : Nat) {L : List InFlight} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext L D (CallState.entry (f :: args) V rd) K →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      (r = f ∨ r < addrSpace) ∧
        ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
          CallGlobal ext (L ++ R₂) D (CallState.entry [r] V' rd') (K ++ K₂) ∧
          CallReads R B (L ++ R₂) D (CallState.entry [r] V' rd') ∧
          (CallState.entry [r] V' rd').ReadsLaid A R resv ∧
          ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
            ∃ o', V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = none
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, L, f, r, args, V, V', rd, rd', K, hargs, hW, hC, hR, h => by
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      obtain ⟨K₂, hC₂, hR₂, hW₂⟩ := DecEach.callGlobal hB hp hC hR hW hd
      exact ⟨.inl rfl, [], K₂, UntrackedResets.nil _, fun _ => rfl, by simpa using hC₂, by simpa using hR₂, hW₂,
        (DecEach.keepsBodies hd).2⟩
    · simp only [ApplyAux, hp, ite_false] at h
      obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
      have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
      have hfix : ∀ w ∈ fixed, w < addrSpace := fun w hw =>
        (hW.objAt (.root (.inl hf)) ho).2.1.2.2.2.2.2.1 w (by simpa [ObjBody.fields] using hw)
      have hfa : ∀ k, ∀ w ∈ fixed ++ args.take k, w < addrSpace := fun k w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hfix w hw
        · exact hargs w (List.mem_of_mem_take hw)
      split at h
      · obtain ⟨K₂, hC₂, hR₂, hW₂, hk₂⟩ := FixArgs.callGlobal_keeps hpk hG hB hW hp hC hR h
        exact ⟨.inr (FixArgs.result_lt h), [], K₂, UntrackedResets.nil _, fun _ => rfl, by simpa using hC₂,
          by simpa using hR₂, hW₂, hk₂⟩
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        obtain ⟨K₁, hC₁, hR₁, hW₁⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR hrel
        obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, -, hR₂, hW₂, hk₂⟩ :=
          CodeCall.globalInv_events (l := fixed ++ args) (rest := [])
          (by rw [List.append_nil]; exact hW₁) (hSG fn spec hs)
          (fun hl hu hE => hS fn spec hs _ _ _ (fun w hw => by
            rcases List.mem_append.mp hw with hw | hw
            · exact hfix w hw
            · exact hargs w hw) hl hu hE hpre) hpost hG hB
          (by rw [List.append_nil]; exact hC₁) (by rw [List.append_nil]; exact hR₁)
        exact ⟨.inr hg, R₂, K₁ ++ K₂, hU₂, fun hops => hz₂ (hops fn spec hs), by rwa [List.append_assoc] at hC₂, hR₂, hW₂,
          untracked_keep_trans (ReleaseClosure.keepsBodies hrel fun c o h => (hC.objs c o h).1).2 hk₂⟩
      · obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        obtain ⟨hg, R₁, K₁, hF₁, hz₁, hC₃, hR₃, hW₃, hk₁⟩ := OverCall.callGlobal_events hG hB hW hp ho hC hR
          (hSG fn spec hs) hcall (fun hl hu hE => hS fn spec hs _ _ _ (hfa _) hl hu hE hpre) hpost hret
        obtain ⟨hr, R₂, K₂, hF₂, hz₂, hC', hR', hW', hk₂⟩ := ApplyAux.callGlobal_events hS hpk hSG hG hB fuel
          (fun w hw => hargs w (List.mem_of_mem_drop hw)) hW₃ hC₃ hR₃ happ
        exact ⟨.inr (hr.elim (fun e => e ▸ hg) id), R₁ ++ R₂, K₁ ++ K₂,
          (hF₁.mono hk₂).append hF₂, fun hops => by rw [hz₁ (hops fn spec hs), hz₂ hops]; rfl,
          by simpa only [List.append_assoc] using hC', by simpa only [List.append_assoc] using hR', hW',
          untracked_keep_trans hk₁ hk₂⟩

/-- **Application over the global invariant**: every return of an
application, through each arm of `apply.cpp` and at every depth of
over-application, from a state over the invariant on the closure and
the arguments (`CallGlobal`) with the premise (`CallReads`) and the
layout of what it reads (`CallState.ReadsLaid`), every callee legal at
the layout of its entry (`CodeSpecs.LegalLaid`) and declaring only
globals among the roots `R`, is a state over the invariant on the
result, the premise and the layout holding there. No count is asked to
be exact: an object may have more edges than its count, `stale` ones
(the invariant's ledger), and the bytes of an object the call does not
read need not encode it. The ledger gains some skips `K₂`, each at an
untracked count after the application (`CallGlobal.skips`): this states
that the invariant is kept, not which skips the application records
(each code's run's are exact, `CodeCall.globalInv`). The result is the
closure word (a tagged scalar's arm) or below `addrSpace`.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `ApplyAux.callGlobal_events`
records the resets. -/
theorem ApplyAux.callGlobal {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) :
    ∀ (fuel : Nat) {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext L D (CallState.entry (f :: args) V rd) K →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      (r = f ∨ r < addrSpace) ∧
        ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
          CallReads R B L D (CallState.entry [r] V' rd') ∧
          (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  intro fuel f r args V V' rd rd' K hargs hW hC hR h
  obtain ⟨hr, R₂, K₂, hU₂, -, hC₂, hR₂, hW₂, -⟩ :=
    ApplyAux.callGlobal_events hS hpk hSG hG hB fuel hargs hW hC hR h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨hr, K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂⟩

/-- **`Apply` over the global invariant**, from the invariant with the
closure's and the arguments' references among the threads', the counts
in range, the premise (`CallReads`) and the layout of what the
application reads (`CallState.ReadsLaid`) at entry: every return leaves
the invariant with the result's reference, the codes' marks' resets and
some skips appended at untracked counts (`ApplyAux.callGlobal_events`), and the
premise (on the ledger with the resets) and the layout on the result. -/
theorem Apply.globalInv_events {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B (L ++ R₂) D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨-, R₂, K₂, hF, hz, hC, hR', hW', -⟩ := ApplyAux.callGlobal_events hS hpk hSG hG hB _ hargs hW
    (CallGlobal.entry_laid hW h hK hrange) hR hap.2
  refine ⟨R₂, K₂, hF, hz, hC.skips, ?_, fun c o h => (hC.objs c o h).1, hR', hW'⟩
  have := hC.inv.congr_held (held' := fun q => ext q + resultRefs r q) fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton]
  rwa [List.append_assoc] at this

/-- **`Apply` over the global invariant**, from the invariant with the
closure's and the arguments' references among the threads', the counts
in range, the premise (`CallReads`) and the layout of what the
application reads (`CallState.ReadsLaid`) at entry: every return leaves
the invariant with the result's reference, some skips appended at
untracked counts, and the premise and the layout on the result.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `Apply.globalInv_events`
records the resets. -/
theorem Apply.globalInv {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨-, K₂, hC, hR', hW'⟩ := ApplyAux.callGlobal hS hpk hSG hG hB _ hargs hW
    (CallGlobal.entry_laid hW h hK hrange) hR hap.2
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton], fun c o h => (hC.objs c o h).1, hR', hW'⟩

end ArmsCall

/-! ## Forcing a thunk -/

theorem thunk_closure_refs {size c : Nat} (hc0 : c ≠ 0) (q : Nat) :
    (ObjBody.sealed .thunk size [0, c]).refs.count q = argRefs [c, box 0] q := by
  have hb : IsScalar (box 0) := box_isScalar 0
  have h0 : ¬ IsScalar 0 := by unfold IsScalar; omega
  by_cases hq : IsScalar q
  · simp only [argRefs, hq, ite_true]
    refine List.count_eq_zero.mpr fun hm => ?_
    simp only [ObjBody.refs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨-, hm⟩ := hm
    simp [hq] at hm
  · have hqb : q ≠ box 0 := fun e => hq (e ▸ hb)
    by_cases hqc : q = c
    · subst hqc; simp [argRefs, ObjBody.refs, hq, hc0, h0, Ne.symm hqb]
    · simp [argRefs, ObjBody.refs, hq, h0, Ne.symm hqc, Ne.symm hqb]
      exact List.count_eq_zero.mpr fun hm => hqc (List.mem_singleton.mp (List.mem_filter.mp hm).1)

theorem thunk_value_refs {size r : Nat} (hr0 : ¬ IsScalar r → r ≠ 0) (q : Nat) :
    (ObjBody.sealed .thunk size [r, 0]).refs.count q = argRefs [r] q := by
  by_cases hq : IsScalar q
  · simp only [argRefs, hq, ite_true]
    refine List.count_eq_zero.mpr fun hm => ?_
    simp only [ObjBody.refs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl | rfl, h⟩ <;> simp_all
  · by_cases hqr : q = r
    · subst hqr; simp [argRefs, ObjBody.refs, hq, hr0 hq]
    · simp [argRefs, ObjBody.refs, hq, Ne.symm hqr]
      refine List.count_eq_zero.mpr fun hm => ?_
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
      rcases hm1 with rfl | rfl
      · exact hqr rfl
      · simp at hm2


theorem argRefs_nil (q : Nat) : argRefs [] q = 0 := by simp [argRefs]

theorem thunk_empty_refs (size : Nat) : (ObjBody.sealed .thunk size [0, 0]).refs = [] := by
  simp [ObjBody.refs]

/-- Replacing an object's body keeps its header, so the skips stay at
untracked counts. -/
theorem UntrackedSkips.setBody {H : LeanHeap} {K : List InFlight} {p : Nat} {op : Obj}
    (h : UntrackedSkips H K) (hp : H p = some op) (b : ObjBody) :
    UntrackedSkips (H.set p (op.1, b)) K :=
  h.mono fun c o hc hu hraw => by
    by_cases e : c = p
    · rw [e, hp] at hc; cases hc
      exact ⟨(op.1, b), by simp [LeanHeap.set, e], hu, hraw⟩
    · exact ⟨o, by simp [LeanHeap.set, e, hc], hu, hraw⟩

theorem untracked_keep_setBody {H : LeanHeap} {p : Nat} {op : Obj} (hp : H p = some op)
    (b : ObjBody) : ∀ c o, H c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', H.set p (op.1, b) c = some o' ∧ (rcKind o'.1.rc).logical = none := fun c o hc hu => by
  by_cases e : c = p
  · rw [e, hp] at hc; cases hc
    exact ⟨(op.1, b), by simp [LeanHeap.set, e], hu⟩
  · exact ⟨o, by simp [LeanHeap.set, e, hc], hu⟩

/-- **A thunk's body replaced** over the invariant, after earlier skips:
the references it drops pass to the threads, those it gains from them,
when the thunk is one the call reads from its roots (so no entry is
from it) and nothing it drops or gains is unreferenced. -/
theorem GlobalInv.setBody_thunk {V : AllocView} {held held' : Nat → Nat} {L : List InFlight}
    {D : List Nat} {p : Nat} {op : Obj} (h : GlobalInv V held L D) (hp : V.heap p = some op)
    (b : ObjBody)
    (hbal : ∀ c, b.refs.count c + held' c = op.2.refs.count c + held c)
    (hU : ∀ c, c ∈ D ∨ V.heap c = none → held c = 0 →
      b.refs.count c = 0 ∧ op.2.refs.count c = 0 ∧ held' c = 0)
    (hsrc : ∀ x ∈ L, x.src ≠ some p) :
    GlobalInv { V with heap := V.heap.set p (op.1, b) } held' L D := by
  refine ⟨GlobalCount.setBody h.1 hp b (fun c => by have := hbal c; omega)
    (fun c hc hU1 => ?_) (fun src c => ?_), h.2⟩
  · obtain ⟨h1, h2, h3⟩ := hU c hc hU1.1
    exact ⟨by rw [h1, h2], by rw [h3, hU1.1], fun x hx _ => .inl hx, fun _ => rfl⟩
  · by_cases e : src = p
    · subst e
      have hn : InFlight.stale src c ∉ L := fun hm => hsrc _ hm rfl
      rw [List.count_eq_zero.mpr hn]; exact Nat.zero_le _
    · simp only [LeanHeap.set, e, ite_false]
      exact h.1.stale_le src c

/-- **No entry's kept target is kept only through the thunk `t`'s
closure slot**: the target of each entry without a source, at a tracked
count, kept (`Kept`), stays kept with the slot cleared. Forcing `t`
hands the closure's reference from the slot to the application
(`ThunkForce.cleared`), which may drop it; what the slot's edge alone
kept is then the call's to exhaust, and an entry about it would no
longer be admitted. Only the ledger's targets are asked: an object no
entry is about may lose its witness (an unshared thunk at a stuck count
keeping its closure, the closure's only reference the slot's). -/
def ThunkKeptOff (B : Nat → Nat) (L : List InFlight) (D : List Nat) (t : Nat) (V : AllocView) :
    Prop :=
  ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
    ∀ x ∈ L, x.src = none → ∀ o, V.heap x.target = some o → (rcKind o.1.rc).logical.isSome →
      Kept B L D V.heap x.target → Kept B L D (V.setThunk t hdr size 0 0).heap x.target

/-- **Clearing the slot keeps what keeps the closure**: the cleared
heap differs from `V`'s at the thunk's closure edge alone, so every kept
object stays kept when the closure does. -/
theorem Kept.clearSlot {B : Nat → Nat} {L : List InFlight} {D : List Nat} {t : Nat}
    {V : AllocView} {hdr : ObjHdr} {size c : Nat}
    (ht : V.heap t = some (hdr, .sealed .thunk size [0, c]))
    (h : Kept B L D V.heap c → Kept B L D (V.setThunk t hdr size 0 0).heap c) {y : Nat}
    (hy : Kept B L D V.heap y) : Kept B L D (V.setThunk t hdr size 0 0).heap y := by
  induction hy with
  | root hcD hb => exact .root hcD hb
  | @untracked a o ho hl =>
    by_cases e : a = t
    · subst e; rw [ht] at ho; cases ho
      exact .untracked (o := (hdr, .sealed .thunk size [0, 0]))
        (by simp [AllocView.setThunk, LeanHeap.set]) hl
    · exact .untracked (by simp only [AllocView.setThunk, LeanHeap.set, e, ↓reduceIte]; exact ho) hl
  | @edge y a oy hy hoy hlt hcD hb ih =>
    by_cases e : y = t
    · subst e
      rw [ht] at hoy; cases hoy
      by_cases ea : a = c
      · subst ea; exact h (.edge hy ht hlt hcD hb)
      · exfalso
        have : ((hdr, ObjBody.sealed .thunk size [0, c]) : Obj).2.refs.count a = 0 :=
          List.count_eq_zero.mpr fun hm => by
            obtain ⟨hm, hw⟩ := List.mem_filter.mp hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl
            · simp at hw
            · exact ea rfl
        omega
    · exact .edge ih (by simp only [AllocView.setThunk, LeanHeap.set, e, ↓reduceIte]; exact hoy)
        hlt hcD hb

/-- So `ThunkKeptOff` holds when clearing the slot keeps the closure
kept (`Kept.clearSlot`). -/
theorem ThunkKeptOff.of_slot {B : Nat → Nat} {L : List InFlight} {D : List Nat} {t : Nat}
    {V : AllocView}
    (h : ∀ hdr size c, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      Kept B L D V.heap c → Kept B L D (V.setThunk t hdr size 0 0).heap c) :
    ThunkKeptOff B L D t V := fun hdr size c ht _ _ _ _ _ _ hy =>
  Kept.clearSlot ht (h hdr size c ht) hy

section Thunks

variable {E : RuntimeEnv A} {R Q : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat} {resv : List (Nat × Nat)}

theorem setThunk_rcRange {V : AllocView} {t : Nat} {hdr : ObjHdr} {size v c : Nat} {o : Obj}
    (ht : V.heap t = some o) (he : o.1 = hdr) (hr : ∀ c o, V.heap c = some o → RcRange o.1.rc) :
    ∀ q o', (V.setThunk t hdr size v c).heap q = some o' → RcRange o'.1.rc :=
  LeanHeap.set_rcRange hr (by rw [← he]; exact hr t o ht)

/-- Setting a thunk's slots adds no object, keeps its header, and keeps
every object's allocator backing (a thunk's is any block at its address,
`AllocBacked`). -/
theorem setThunk_storage {V : AllocView} {t : Nat} {hdr : ObjHdr} {size v c : Nat}
    {ws : List Nat} (ht : V.heap t = some (hdr, .sealed .thunk size ws)) :
    (∀ q o', V.heap q = none → (V.setThunk t hdr size v c).heap q = some o' →
      (rcKind o'.1.rc).logical.isSome → AllocBacked (V.setThunk t hdr size v c) q o' ∧ Packable q) ∧
    ∀ q o o', V.heap q = some o → (V.setThunk t hdr size v c).heap q = some o' →
      (rcKind o'.1.rc).logical.isSome →
      (rcKind o.1.rc).logical.isSome ∧
        (AllocBacked V q o → AllocBacked (V.setThunk t hdr size v c) q o') := by
  refine ⟨fun q o' hn ho' _ => ?_, fun q o o' ho ho' hl => ?_⟩
  · have e : q ≠ t := fun e => by rw [e, ht] at hn; cases hn
    have ho' : V.heap.set t _ q = some o' := ho'
    simp only [LeanHeap.set, e, ite_false, hn] at ho'; cases ho'
  · have ho' : V.heap.set t (hdr, .sealed .thunk size [v, c]) q = some o' := ho'
    by_cases e : q = t
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at ho'
      rw [ht] at ho; cases ho; subst ho'
      exact ⟨hl, fun h => h⟩
    · simp only [LeanHeap.set, e, ite_false, ho, Option.some.injEq] at ho'
      subst ho'
      exact ⟨hl, fun h => h⟩

/-- **The closure slot cleared**, the first step of forcing a thunk `t`
among the roots, from a state on no tokens over the invariant with the
premise and the layout: the entry state of `lean_apply_1` of the
closure to `box 0`, over the invariant, with the premise and the
layout. -/
theorem ThunkForce.cleared (hG : ∀ g, R g → 0 < ext g)
    {t c size : Nat} {hdr : ObjHdr} {V : AllocView} {rd rd₁ : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd))
    (ht : V.heap t = some (hdr, .sealed .thunk size [0, c])) (hc0 : c ≠ 0)
    (hoff : ∀ x ∈ L, x.src = none → ∀ o, V.heap x.target = some o →
      (rcKind o.1.rc).logical.isSome → Kept B L D V.heap x.target →
      Kept B L D (V.setThunk t hdr size 0 0).heap x.target)
    (hw1 : WritesOnly rd rd₁ (t + 16) 8) (hz1 : WordAt rd₁ (t + 16) 0) :
    CallGlobal ext L D (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) K ∧
      CallReads R B L D (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) ∧
      (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁).ReadsLaid A R resv := by
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hcA : c < addrSpace :=
    (hW.objAt htR ht).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])
  have hargs : ∀ w ∈ [box 0], w < addrSpace := fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega
  -- the closure slot cleared
  have hnosrc : ∀ x ∈ L ++ K, x.src ≠ some t :=
    hC.skips.no_src fun x hx => (hR.cleanSource x hx t htR).1
  have hcmem : ∀ q, 0 < argRefs [c, box 0] q → q = c ∧
      q ∈ (ObjBody.sealed .thunk size [0, c]).refs := fun q hq => by
    rw [← thunk_closure_refs hc0] at hq
    have hm := List.count_pos_iff.mp hq
    refine ⟨?_, hm⟩
    simp only [ObjBody.refs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm.1 with rfl | rfl
    · simp at hm
    · rfl
  have hG₁ : GlobalInv (V.setThunk t hdr size 0 0) (fun q => ext q + argRefs [c, box 0] q)
      (L ++ K) D :=
    GlobalInv.setBody_thunk (V := V) hC.inv ht (.sealed .thunk size [0, 0]) (fun q => by
        show _ + (ext q + argRefs [c, box 0] q) = _ + (ext q + argRefs [] q)
        rw [thunk_closure_refs hc0, thunk_empty_refs, argRefs_nil, List.count_nil]
        show 0 + _ = argRefs [c, box 0] q + _; omega)
      (fun q hq h0 => by
        have h0 : ext q + argRefs [] q = 0 := h0
        have hq0 : argRefs [c, box 0] q = 0 := by
          refine Nat.eq_zero_of_not_pos fun hne => ?_
          obtain ⟨rfl, hm⟩ := hcmem q hne
          have hcR : (CallState.entry [] V rd).Reads R q := .edge htR ht hm
          rcases hq with hq | hq
          · exact hC.not_mem_D hG hR hcR hq
          · obtain ⟨-, ow, how, -⟩ := hC.refs_live_reads hG hR htR ht q hm
            have how : V.heap q = some ow := how
            rw [hq] at how; cases how
        refine ⟨by rw [thunk_empty_refs]; rfl, by
          show (ObjBody.sealed .thunk size [0, c]).refs.count q = 0
          rw [thunk_closure_refs hc0]; exact hq0, ?_⟩
        rw [argRefs_nil] at h0
        show ext q + argRefs [c, box 0] q = 0; omega)
      hnosrc
  have hK₁ : UntrackedSkips (V.setThunk t hdr size 0 0).heap K :=
    UntrackedSkips.setBody (H := V.heap) hC.skips ht _
  have hroot₁ : ∀ q, 0 < argRefs [c, box 0] q ∨ R q →
      (CallState.entry [] V rd).Reads R q ∨ V.heap q = none := fun q hq => by
    rcases hq with hq | hq
    · obtain ⟨rfl, hm⟩ := hcmem q hq
      exact .inl (.edge htR ht hm)
    · exact .inl (.root (.inr hq))
  have hbody₁ : ∀ b ob', (V.setThunk t hdr size 0 0).heap b = some ob' →
      (∃ ob, V.heap b = some ob ∧ ob'.2 = ob.2) ∨
        ∀ c ∈ ob'.2.refs, (CallState.entry [] V rd).Reads R c := fun b ob' hb => by
    have hb : (V.heap.set t (hdr, .sealed .thunk size [0, 0])) b = some ob' := hb
    by_cases e : b = t
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb
      subst hb
      exact .inr fun _ hm => by simp [ObjBody.refs] at hm
    · simp only [LeanHeap.set, e, ite_false] at hb
      exact .inl ⟨ob', hb, rfl⟩
  have hW₁ : (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁).ReadsLaid A R resv :=
    hW.entry_of (fun _ hX hV => hV.clearThunkSlot (hX t _ htR ht) ht hw1 hz1) hroot₁ hbody₁
      (setThunk_storage ht).1 (fun q o o' _ => (setThunk_storage ht).2 q o o') fun _ _ hb => hb
  have hC₁ : CallGlobal ext L D (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) K :=
    CallGlobal.entry_laid hW₁ hG₁ hK₁ (setThunk_rcRange ht rfl hrange)
  have hR₁ : CallReads R B L D (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) :=
    CallReads.next_of_kept hC.inv.1 hR hroot₁ hbody₁ (untracked_keep_setBody (H := V.heap) ht _)
      hoff fun y o b hp ho => by
        have e : y ≠ t := fun e => by
          subst e; exact (hR.cleanSource _ (List.count_pos_iff.mp hp) y htR).2 b rfl
        have ho : V.heap y = some o := ho
        exact ⟨o, show V.heap.set t _ y = some o by simp [LeanHeap.set, e, ho], rfl⟩
  exact ⟨hC₁, hR₁, hW₁⟩

/-- **Forcing a thunk over the global invariant** (`ThunkForce`), from a
state on no tokens over the invariant with the premise and the layout,
the thunk among the roots `R` (a reference the caller keeps, which no
entry discounts and the forcing cannot release): its closure slot
cleared passes the closure's reference to the application
(`GlobalInv.setBody_thunk`), the application keeps the invariant, the
premise and the layout (`ApplyAux.callGlobal_events`), and the result's
reference passes to the thunk's value slot. The value is one the call
reads, through the thunk. -/
theorem ThunkForce.callGlobal_events {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      CallGlobal ext (L ++ R₂) D (CallState.entry [] V' rd') (K ++ K₂) ∧
      CallReads R B (L ++ R₂) D (CallState.entry [] V' rd') ∧
      (CallState.entry [] V' rd').ReadsLaid A R resv ∧
      (¬ IsScalar r → (CallState.entry [] V' rd').Reads R r) := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hcA : c < addrSpace :=
    (hW.objAt htR ht).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])
  have hargs : ∀ w ∈ [box 0], w < addrSpace := fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega
  obtain ⟨hC₁, hR₁, hW₁⟩ := ThunkForce.cleared hG hW hRt hC hR ht hc0 (hoff _ _ _ ht) hw1 hz1
  -- the application
  obtain ⟨hrc, R₂, K₂, hF₂, hz₂, hC₂, hR₂, hW₂, -⟩ := ApplyAux.callGlobal_events hS hpk hSG hG hB _ hargs hW₁ hC₁ hR₁ happ.2
  have hrA : r < addrSpace := hrc.elim (fun e => e ▸ hcA) id
  have hr0 : ¬ IsScalar r → r ≠ 0 := fun hns e => by
    have hpos : 0 < argRefs [r] r := by simp [argRefs, hns]
    cases hr : V₂.heap r with
    | none =>
      have h0 : ext r + argRefs [r] r = 0 := (hC₂.inv.1.unref (.inr hr)).1
      omega
    | some o =>
      subst e
      exact (hW₂.ok hr).1.1 rfl
  -- the value stored
  have htR₂ : (CallState.entry [r] V₂ rd₂).Reads R t := .root (.inr hRt)
  have hnosrc₂ : ∀ x ∈ (L ++ R₂) ++ (K ++ K₂), x.src ≠ some t :=
    hC₂.skips.no_src fun x hx => (hR₂.cleanSource x hx t htR₂).1
  have hG₃ : GlobalInv (V₂.setThunk t hdr₂ size r 0) (fun q => ext q + argRefs [] q)
      ((L ++ R₂) ++ (K ++ K₂)) D :=
    GlobalInv.setBody_thunk (V := V₂) hC₂.inv ht2 (.sealed .thunk size [r, 0]) (fun q => by
        show _ + (ext q + argRefs [] q) = _ + (ext q + argRefs [r] q)
        rw [thunk_value_refs hr0, argRefs_nil]
        show _ = (ObjBody.sealed .thunk size [0, 0]).refs.count q + _
        rw [thunk_empty_refs, List.count_nil]; omega)
      (fun q _ h0 => by
        have h0 : ext q + argRefs [r] q = 0 := h0
        refine ⟨by rw [thunk_value_refs hr0]; omega, by
          show (ObjBody.sealed .thunk size [0, 0]).refs.count q = 0
          rw [thunk_empty_refs]; rfl, ?_⟩
        show ext q + argRefs [] q = 0
        rw [argRefs_nil]; omega)
      hnosrc₂
  have hrefs : ∀ q, q ∈ (ObjBody.sealed .thunk size [r, 0]).refs → q = r ∧ ¬ IsScalar r :=
    fun q hm => by
      simp only [ObjBody.refs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl | rfl, h⟩
      · exact ⟨rfl, (by simpa using h : ¬ IsScalar q ∧ ¬ q = 0).1⟩
      · simp at h
  have hroot₃ : ∀ q, 0 < argRefs [] q ∨ R q →
      (CallState.entry [r] V₂ rd₂).Reads R q ∨ V₂.heap q = none := fun q hq => by
    rcases hq with hq | hq
    · exact absurd hq (by simp [argRefs])
    · exact .inl (.root (.inr hq))
  have hbody₃ : ∀ b ob', (V₂.setThunk t hdr₂ size r 0).heap b = some ob' →
      (∃ ob, V₂.heap b = some ob ∧ ob'.2 = ob.2) ∨
        ∀ c ∈ ob'.2.refs, (CallState.entry [r] V₂ rd₂).Reads R c := fun b ob' hb => by
    have hb : (V₂.heap.set t (hdr₂, .sealed .thunk size [r, 0])) b = some ob' := hb
    by_cases e : b = t
    · subst e
      simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb
      subst hb
      refine .inr fun q hm => ?_
      obtain ⟨rfl, hns⟩ := hrefs q hm
      exact .root (.inl (by simp [CallState.entry, argRefs, hns]))
    · simp only [LeanHeap.set, e, ite_false] at hb
      exact .inl ⟨ob', hb, rfl⟩
  have hW₃ : (CallState.entry [] (V₂.setThunk t hdr₂ size r 0) rd').ReadsLaid A R resv :=
    hW₂.entry_of (fun _ hX hV => hV.setThunkValue (hX t _ htR₂ ht2) ht2 hw2 hv2 hrA) hroot₃ hbody₃
      (setThunk_storage ht2).1 (fun q o o' _ => (setThunk_storage ht2).2 q o o') fun _ _ hb => hb
  refine ⟨R₂, K₂, hF₂.mono (untracked_keep_setBody (H := V₂.heap) ht2 _), hz₂, CallGlobal.entry_laid hW₃ hG₃ (UntrackedSkips.setBody (H := V₂.heap) hC₂.skips ht2 _)
    (setThunk_rcRange ht2 rfl fun c o h => (hC₂.objs c o h).1),
    CallReads.next_of_kept hC₂.inv.1 hR₂ hroot₃ hbody₃ (untracked_keep_setBody (H := V₂.heap) ht2 _)
      (fun _ _ _ _ _ _ hy => Kept.transport_refs (fun c o _ ho => by
          have ho : V₂.heap c = some o := ho
          by_cases e : c = t
          · subst e; rw [ht2] at ho; cases ho
            exact ⟨(hdr₂, .sealed .thunk size [r, 0]),
              show V₂.heap.set c _ c = _ by simp [LeanHeap.set], fun a => by simp [ObjBody.refs]⟩
          · exact ⟨o, show V₂.heap.set t _ c = _ by simp [LeanHeap.set, e, ho], fun _ => Nat.le_refl _⟩)
        (untracked_keep_setBody (H := V₂.heap) ht2 _) hy)
      (fun y o b hp ho => by
        have e : y ≠ t := fun e => by
          subst e; exact (hR₂.cleanSource _ (List.count_pos_iff.mp hp) y htR₂).2 b rfl
        have ho : V₂.heap y = some o := ho
        exact ⟨o, show V₂.heap.set t _ y = some o by simp [LeanHeap.set, e, ho], rfl⟩),
    hW₃, fun hns => ?_⟩
  refine .edge (.root (.inr hRt)) (o := (hdr₂, .sealed .thunk size [r, 0]))
    (show V₂.heap.set t _ t = _ by simp [LeanHeap.set]) ?_
  simp [ObjBody.refs, hns, hr0 hns]

/-- **Forcing a thunk over the global invariant** (`ThunkForce`), from a
state on no tokens over the invariant with the premise and the layout,
the thunk among the roots `R` (a reference the caller keeps, which no
entry discounts and the forcing cannot release): its closure slot
cleared passes the closure's reference to the application
(`GlobalInv.setBody_thunk`), the application keeps the invariant, the
premise and the layout (`ApplyAux.callGlobal`), and the result's
reference passes to the thunk's value slot. The value is one the call
reads, through the thunk.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `ThunkForce.callGlobal_events`
records the resets. -/
theorem ThunkForce.callGlobal {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [] V' rd') ∧
      (CallState.entry [] V' rd').ReadsLaid A R resv ∧
      (¬ IsScalar r → (CallState.entry [] V' rd').Reads R r) := by
  obtain ⟨R₂, K₂, hU₂, -, hC₂, hR₂, hW₂, hr⟩ :=
    ThunkForce.callGlobal_events hS hpk hSG hG hB hW hRt hC hR hoff h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂, hr⟩

/-- **`lean_thunk_get` over the global invariant**: a forced thunk's
value read with no effect, an unforced one forced
(`ThunkForce.callGlobal_events`). The value is one the call reads, through the
thunk. -/
theorem ThunkGetAny.callGlobal_events {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      CallGlobal ext (L ++ R₂) D (CallState.entry [] V' rd') (K ++ K₂) ∧
      CallReads R B (L ++ R₂) D (CallState.entry [] V' rd') ∧
      (CallState.entry [] V' rd').ReadsLaid A R resv ∧
      (¬ IsScalar r → (CallState.entry [] V' rd').Reads R r) := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.callGlobal_events hS hpk hSG hG hB hW hRt hC hR hoff h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨hdr', size', c', hth', hr0, hV', hrd'⟩ := h
    subst V' rd'
    rw [hth] at hth'
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sealed.injEq, List.cons.injEq] at hth'
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hth'
    refine ⟨[], [], UntrackedResets.nil _, fun _ => rfl, by simpa using hC, by simpa using hR, hW, fun hns => ?_⟩
    exact .edge (.root (.inr hRt)) hth (by simp [ObjBody.refs, hns, hr0])

/-- **`lean_thunk_get` over the global invariant**: a forced thunk's
value read with no effect, an unforced one forced
(`ThunkForce.callGlobal`). The value is one the call reads, through the
thunk.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `ThunkGetAny.callGlobal_events`
records the resets. -/
theorem ThunkGetAny.callGlobal {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [] V' rd') ∧
      (CallState.entry [] V' rd').ReadsLaid A R resv ∧
      (¬ IsScalar r → (CallState.entry [] V' rd').Reads R r) := by
  obtain ⟨R₂, K₂, hU₂, -, hC₂, hR₂, hW₂, hr⟩ :=
    ThunkGetAny.callGlobal_events hS hpk hSG hG hB hW hRt hC hR hoff h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂, hr⟩

/-- **`lean_thunk_get_own` over the global invariant**: `lean_thunk_get`
(`ThunkGetAny.callGlobal_events`), then `lean_inc` of the value, one the call
reads, so not being deleted (`GlobalInv.incRefN_skips`): the call gains
the result's reference, the ledger the increment's skips, at an untracked
count. -/
theorem ThunkGetOwn.callGlobal_events {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      CallGlobal ext (L ++ R₂) D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R B (L ++ R₂) D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨R₁, K₁, hF₁, hz₁, hC₁, hR₁, hW₁, hrR⟩ := ThunkGetAny.callGlobal_events hS hpk hSG hG hB hW hRt hC hR hoff hget
  by_cases hs : IsScalar r
  · simp only [Inc, hs, ite_true] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    have e : ∀ q, argRefs [r] q = 0 := fun q => by rw [argRefs_cons_scalar hs, argRefs_nil]
    have hroots : ∀ q, 0 < argRefs [r] q ∨ R q → 0 < argRefs [] q ∨ R q :=
      fun q hq => hq.imp (fun h => absurd h (by rw [e]; omega)) id
    refine ⟨R₁, K₁, hF₁, hz₁, CallGlobal.entry (hC₁.inv.congr_held fun q => ?_) hC₁.skips hC₁.objs,
      hR₁.of_roots rfl hroots,
      hW₁.mono rfl rfl (fun c hc => hc.mono_roots hroots) (fun _ h => by cases h)
        fun b hb => hW₁.reserved b hb⟩
    show ext q + argRefs [] q = ext q + argRefs [r] q
    rw [e, argRefs_nil]
  · simp only [Inc, hs, ite_false] at hinc
    have hra : ∀ o, V₁.heap r = some o → RcRange o.1.rc := fun o ho => (hC₁.objs r o ho).1
    obtain ⟨o, ho, hH, hK₂, hG₂⟩ := GlobalInv.incRefN_skips (V := V₁) hC₁.inv hC₁.skips
      (hC₁.not_mem_D hG hR₁ (hrR hs)) hra hinc
    have hroot : ∀ q, 0 < argRefs [r] q ∨ R q →
        (CallState.entry [] V₁ rd₁).Reads R q ∨ V₁.heap q = none := fun q hq => by
      rcases hq with hq | hq
      · have hq : 0 < argRefs [r] q := hq
        rw [argRefs_singleton] at hq
        by_cases e : q = r
        · subst e; exact .inl (hrR hs)
        · simp [resultRefs, e] at hq
      · exact .inl (.root (.inr hq))
    have hbody : ∀ b ob', V'.heap b = some ob' → (∃ ob, V₁.heap b = some ob ∧ ob'.2 = ob.2) ∨
        ∀ c ∈ ob'.2.refs, (CallState.entry [] V₁ rd₁).Reads R c := fun b ob' hb => by
      have hb : V₁.heap.setRc r (LeanObjectModel.incRefN o.1.rc 1) b = some ob' := by
        rw [← hH]; exact hb
      refine .inl ?_
      by_cases e : b = r
      · subst e
        simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hb
        exact ⟨o, ho, by rw [← hb]⟩
      · simp only [LeanHeap.setRc, e, ite_false] at hb
        exact ⟨ob', hb, rfl⟩
    have hW₂ : (CallState.entry [r] V' rd').ReadsLaid A R resv :=
      hW₁.entry_of (fun _ _ hV => hV.incRefN hinc) hroot hbody
        (fun c oc hn hc _ => by
          change V'.heap c = some oc at hc
          rw [hH] at hc
          obtain ⟨o₀, h₀, -⟩ := setRc_some hc; rw [hn] at h₀; cases h₀)
        (DropStorage.surv_of (s := CallState.entry [] V₁ rd₁) (t := CallState.entry [r] V' rd')
          (fun c oc oc' hc hc' => by
            change V'.heap c = some oc' at hc'
            rw [hH] at hc'
            obtain ⟨o₀, h₀, hb₀, he₀, -⟩ := setRc_some hc'
            cases h₀.symm.trans hc
            refine ⟨hb₀, he₀, fun n hn => ?_⟩
            obtain ⟨o', -, rfl, -⟩ := hinc; exact hn)
          fun c oc hc hu => by
            rw [show (CallState.entry [r] V' rd').view.heap = _ from hH]
            exact setRc_incRefN_keep (n := 1) ho (hra o ho) c oc hc hu)
        fun b _ hb => by
          obtain ⟨o', -, rfl, -⟩ := hinc; exact hb
    refine ⟨R₁, K₁ ++ _, hF₁.mono (by rw [hH]; exact setRc_incRefN_keep (n := 1) ho (hra o ho)), hz₁,
      CallGlobal.entry_laid hW₂ ?_ (by simpa only [List.append_assoc] using hK₂)
      (fun c oc hc => ?_), ?_, hW₂⟩
    · have := hG₂.congr_held (held' := fun q => ext q + argRefs [r] q) fun q => by
        show ext q + argRefs [] q + (if q = r then 1 else 0) = _
        rw [argRefs_nil, argRefs_singleton]
        simp only [resultRefs, hs, not_false_eq_true, and_true]; omega
      simpa only [List.append_assoc] using this
    · rw [hH] at hc
      obtain ⟨o₀, h₀, -, -, hne⟩ := setRc_some hc
      by_cases e : c = r
      · subst e
        simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hc
        subst hc
        exact incRefN_range 1 (hra o ho)
      · rw [hne e]; exact (hC₁.objs c o₀ h₀).1
    · exact CallReads.next_of hC₁.inv.1 hR₁ hroot hbody
        (fun c oc hc hu => by rw [show (CallState.entry [r] V' rd').view.heap = _ from hH]
                              exact setRc_incRefN_keep (n := 1) ho (hra o ho) c oc hc hu)
        fun c oc _ hc => by
          rw [show (CallState.entry [r] V' rd').view.heap = _ from hH]
          exact LeanHeap.setRc_keeps hc

/-- **`lean_thunk_get_own` over the global invariant**: `lean_thunk_get`
(`ThunkGetAny.callGlobal`), then `lean_inc` of the value, one the call
reads, so not being deleted (`GlobalInv.incRefN_skips`): the call gains
the result's reference, the ledger the increment's skips, at an untracked
count.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `ThunkGetOwn.callGlobal_events`
records the resets. -/
theorem ThunkGetOwn.callGlobal {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨R₂, K₂, hU₂, -, hC₂, hR₂, hW₂⟩ :=
    ThunkGetOwn.callGlobal_events hS hpk hSG hG hB hW hRt hC hR hoff h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂⟩

/-! ## From the global invariant at entry -/

/-- **Forcing a thunk from the global invariant**: the invariant at
entry, with the earlier skips at untracked counts, the counts in range,
the premise (`CallReads`) and the layout of what the call reads
(`CallState.ReadsLaid`); every return leaves the invariant with the
references outside the call as they were (the value's reference is the
thunk's, the value returned borrowed), the premise and the layout.
`ThunkForce` is the forcing by one thread, so a shared thunk, whose
forcing may mark the value or wait on another forcer, is outside it
(`ThunkForcePre`'s `Unshared`). -/
theorem ThunkForce.globalInv_events {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' ext (L ++ (R₂ ++ (K ++ K₂))) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B (L ++ R₂) D (CallState.entry [] V' rd') ∧ (CallState.entry [] V' rd').ReadsLaid A R resv := by
  obtain ⟨R₂, K₂, hF, hz, hC, hR', hW', -⟩ := ThunkForce.callGlobal_events hS hpk hSG hG hB hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf
  refine ⟨R₂, K₂, hF, hz, hC.skips, ?_, fun c o h => (hC.objs c o h).1, hR', hW'⟩
  have := hC.inv.congr_held (held' := ext) fun q => by
    show ext q + argRefs [] q = ext q; rw [argRefs_nil, Nat.add_zero]
  rwa [List.append_assoc] at this

/-- **Forcing a thunk from the global invariant**: the invariant at
entry, with the earlier skips at untracked counts, the counts in range,
the premise (`CallReads`) and the layout of what the call reads
(`CallState.ReadsLaid`); every return leaves the invariant with the
references outside the call as they were (the value's reference is the
thunk's, the value returned borrowed), the premise and the layout.
`ThunkForce` is the forcing by one thread, so a shared thunk, whose
forcing may mark the value or wait on another forcer, is outside it
(`ThunkForcePre`'s `Unshared`).

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `ThunkForce.globalInv_events`
records the resets. -/
theorem ThunkForce.globalInv {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧ GlobalInv V' ext (L ++ (K ++ K₂)) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B L D (CallState.entry [] V' rd') ∧ (CallState.entry [] V' rd').ReadsLaid A R resv := by
  obtain ⟨K₂, hC, hR', hW', -⟩ := ThunkForce.callGlobal hS hpk hSG hG hB hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [] q = ext q; rw [argRefs_nil, Nat.add_zero],
    fun c o h => (hC.objs c o h).1, hR', hW'⟩

/-- **`lean_thunk_get_own` from the global invariant**: as
`ThunkForce.globalInv_events`; every return leaves the invariant with the
result's reference among the threads'. -/
theorem ThunkGetOwn.globalInv_events {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B (L ++ R₂) D (CallState.entry [r] V' rd') ∧ (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨R₂, K₂, hF, hz, hC, hR', hW'⟩ := ThunkGetOwn.callGlobal_events hS hpk hSG hG hB hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hg
  refine ⟨R₂, K₂, hF, hz, hC.skips, ?_, fun c o h => (hC.objs c o h).1, hR', hW'⟩
  have := hC.inv.congr_held (held' := fun q => ext q + resultRefs r q) fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton]
  rwa [List.append_assoc] at this

/-- **`lean_thunk_get_own` from the global invariant**: as
`ThunkForce.globalInv`; every return leaves the invariant with the
result's reference among the threads'.

The ledger with the resets of the codes' marks in skips' place
(`CallGlobal.pad_resets`): this promise has always admitted any skips
that keep the invariant, stating only that it is kept; `ThunkGetOwn.globalInv_events`
records the resets. -/
theorem ThunkGetOwn.globalInv {S : CodeSpecs} (hS : CodeSpecs.LegalLaid E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧ (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨K₂, hC, hR', hW'⟩ := ThunkGetOwn.callGlobal hS hpk hSG hG hB hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hg
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton], fun c o h => (hC.objs c o h).1, hR', hW'⟩

end Thunks

end LeanObjectModel
