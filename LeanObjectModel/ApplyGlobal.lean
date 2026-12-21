/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyInv
public import LeanObjectModel.CallGlobal

/-!
# Application and forcing over the global invariant (milestone 5)

`lean_apply_n` (`ApplyAux`, `Apply`) and the forcing of a thunk
(`ThunkForce`, `ThunkGetAny`, `ThunkGetOwn`) as steps over the global
invariant, sequentially, next to their sequential forms
(`ApplyAux.entryOK` and the others, `ApplyInv.lean`), which give the
view's consistency and the callee's legality.

The entry is the invariant with the closure's and the arguments'
references among the threads' and the skips earlier operations recorded
at untracked counts (`CallGlobal`, its WF parts from the sequential
entry, `CallGlobal.entry_of_wf`), and the ledger premise `CallReads` at
the entry, for read roots `R` that include the callees' declared
globals `G` and are referred to from outside, and objects `Q` the
references outside the call and the ledger keep referenced. The premise
gives each operation's own ledger condition where it runs. The ends are
the same on the result: every arm keeps them, `fix_args`
(`FixArgs.callGlobal`), the release of a saturated call's closure
(`ReleaseClosure.callGlobal`), each of `OverCall`'s and `OverReturn`'s
arms (`OverCall.callGlobal`), a tagged scalar's `DecEach`
(`DecEach.callGlobal`), and the code's run between them
(`CodeCall.globalInv`, from `CallPost.globalInv_reads`, with the tokens
the application keeps over the call among the roots and the references
outside the call). Forcing a thunk the caller keeps among the roots
passes the closure's reference from the thunk to the application and
the result's back (`GlobalInv.setBody_thunk`).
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
addresses without an object; and that keeps every object at an
untracked count at one (`CallReads.next`). -/
theorem CallReads.next_of {held : Nat → Nat} {t : CallState}
    (h : GlobalCount s.view.heap held (L ++ K) D) (hR : CallReads G Q L s)
    (hroot : ∀ q, 0 < t.held q ∨ G q → s.Reads G q ∨ s.view.heap q = none)
    (hbody : ∀ b ob', t.view.heap b = some ob' → (∃ ob, s.view.heap b = some ob ∧ ob'.2 = ob.2) ∨
      ∀ c ∈ ob'.2.refs, s.Reads G c)
    (hkeep : ∀ c o, s.view.heap c = some o → (rcKind o.1.rc).logical = none →
      ∃ o', t.view.heap c = some o' ∧ (rcKind o'.1.rc).logical = none) :
    CallReads G Q L t :=
  CallReads.next h hR ⟨fun c hc => Reachable.back_fresh hroot (fun b ob' c hb hob' hm => by
    rcases hbody b ob' hob' with ⟨ob, hob, he⟩ | hr
    · rcases hb with hb | hb
      · exact .inl (.edge hb hob (he ▸ hm))
      · rw [hb] at hob; cases hob
    · exact .inl (hr c hm)) hc, hkeep⟩

/-- On a transition that keeps the bodies (`KeepsBodies`), with tokens
and roots the state reads. -/
theorem CallReads.next_keeps {held : Nat → Nat} {t : CallState}
    (h : GlobalCount s.view.heap held (L ++ K) D) (hR : CallReads G Q L s)
    (hroot : ∀ q, 0 < t.held q ∨ G q → s.Reads G q) (hk : KeepsBodies s.view.heap t.view.heap) :
    CallReads G Q L t :=
  CallReads.next_of h hR (fun q hq => .inl (hroot q hq)) (fun b ob' hb => .inl (hk.1 b ob' hb)) hk.2

/-- For other roots and tokens on the same heap, reading less. -/
theorem CallReads.of_roots {t : CallState} (h : CallReads G Q L s)
    (hh : t.view.heap = s.view.heap) (hr : ∀ q, 0 < t.held q ∨ G' q → 0 < s.held q ∨ G q) :
    CallReads G' Q L t := by
  intro x hx c hc
  have hc' : s.Reads G c := by
    unfold CallState.Reads at hc ⊢; rw [hh] at hc; exact hc.mono_roots hr
  rw [hh]; exact h x hx c hc'

/-- The references of an object the call reads are allocated objects not
being deleted, at counts in range. -/
theorem CallGlobal.refs_live_reads (h : CallGlobal ext L D s K) (hG : ∀ g, G g → 0 < ext g)
    (hR : CallReads G Q L s) {b : Nat} {ob : Obj} (hb : s.Reads G b)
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
    · exact (hR _ hx b hb).1 rfl
    · have := h.skips.src hx; simp [InFlight.src] at this

/-- **What the closure arms ask of a closure `f` the call holds**: its
count at 1, it is the call's alone (`CallGlobal.exclusiveOK`); its
references allocated, not being deleted, at counts in range; and its
drop's ledger condition (`CallGlobal.dropLedgerOK`), on the ledger with
the skips. -/
theorem CallGlobal.closureOK (h : CallGlobal ext L D s K) (hG : ∀ g, G g → 0 < ext g)
    (hR : CallReads G Q L s) (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c) {f : Nat}
    (hf : 0 < s.held f) :
    (∀ o, s.view.heap f = some o → o.1.rc = 1 →
      StaleOnly (L ++ K) f ∧ ∀ x ∈ L ++ K, x.src ≠ some f) ∧
    (∀ o, s.view.heap f = some o → ∀ w ∈ o.2.refs,
      w ∉ D ∧ ∃ ow, s.view.heap w = some ow ∧ RcRange ow.1.rc) ∧
    DropLedgerOK (L ++ K) s.view.heap f :=
  ⟨fun o ho h1 => by
    obtain ⟨hst, hsrc⟩ := h.exclusiveOK hR hQ hf ho h1
    exact ⟨h.skips.staleOnly ho (by rw [h1]; decide) hst, h.skips.no_src hsrc⟩,
   fun _ ho => h.refs_live_reads hG hR (.root (.inl hf)) ho,
   h.skips.dropLedgerOK (h.dropLedgerOK hR hQ hf)⟩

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

/-! ## The code's run -/

section Code

variable {G R Q : Nat → Prop} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}

/-- **A closure's code called over the global invariant**, from an
application's state on `l ++ rest`: the code runs on `l`, the tokens of
`rest` among the references outside it and their reach among its roots
(so the premise covers what the application keeps over the call), and
every step of its run meets its operation's condition
(`CallPost.globalInv_reads`); after the return the state is on the
result and `rest`, with exactly the run's skips (`TraceSkips` along an
execution the spec admits), and the premise holds there. -/
theorem CodeCall.globalInv {E : RuntimeEnv A} {F : CallFrame} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hI : EntryOK A F G (l ++ rest) V₀ rd₀) (hsub : ∀ q, spec.globals q → G q)
    (hL : ∀ F', EntryOK A F' spec.globals l V₀ rd₀ → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂))) (hGR : ∀ q, G q → R q)
    (hG : ∀ g, R g → 0 < ext g) (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    (hC : CallGlobal ext L D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hR : CallReads R Q L (CallState.entry (l ++ rest) V₀ rd₀)) :
    EntryOK A F G (g :: rest) V₂ rd₂ ∧ g < addrSpace ∧
      ∃ obs K₂, spec.Exec l V₀ rd₀ obs (.ok (g, V₂, rd₂)) ∧
        TraceSkips (CallState.entry l V₀ rd₀) obs.states K₂ ∧
        CallGlobal ext L D (CallState.entry (g :: rest) V₂ rd₂) (K ++ K₂) ∧
        CallReads R Q L (CallState.entry (g :: rest) V₂ rd₂) := by
  have hI' : CallInv A F G ⟨V₀, rd₀, fun q => argRefs l q + argRefs rest q, [], []⟩ :=
    CallInv.of_held (fun q => argRefs_append l rest q) hI
  have hEG : EntryOK A ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ G l V₀ rd₀ :=
    hI'.frame_out
  have hE := hEG.restrictGlobals hsub
  obtain ⟨hE₂, hg⟩ := EntryOK.call hI hsub hL hpost
  obtain ⟨obs, hx⟩ := hpost
  have hcp := (hL _ hE obs _ hx).1
  obtain ⟨-, K₂, hT, hK₂, hG₂, hR₂⟩ := CallPost.globalInv_reads
    (G := fun q => R q ∨ 0 < argRefs rest q) (ext := fun q => ext q + argRefs rest q)
    (fun q hq => .inl (hGR q (hsub q hq)))
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun c hc => by have := hQ c hc; push_cast; omega)
    (CallReads.of_roots (t := CallState.entry l V₀ rd₀) hR rfl fun q hq => by
      show 0 < argRefs (l ++ rest) q ∨ R q
      rw [argRefs_append]
      rcases hq with hq | hq | hq
      · exact .inl (by have : 0 < argRefs l q := hq; omega)
      · exact .inr hq
      · exact .inl (by omega))
    hC.frame_out hcp
  refine ⟨hE₂, hg, obs, K₂, hx, hT, CallGlobal.entry (hG₂.congr_held fun q => ?_) hK₂
    (fun c o ho => by
      have hw := (hE₂.wf.1.1 c o ho).2.1
      exact ⟨Obj.rcRange hw, by have := Obj.extent_ge hw; omega⟩),
    hR₂.of_roots rfl fun q hq => ?_⟩
  · show ext q + argRefs rest q + resultRefs g q = ext q + argRefs (g :: rest) q
    rw [show g :: rest = [g] ++ rest from rfl, argRefs_append, argRefs_singleton]; omega
  · show 0 < resultRefs g q ∨ (R q ∨ 0 < argRefs rest q)
    rcases hq with hq | hq
    · have : 0 < argRefs ([g] ++ rest) q := hq
      rw [argRefs_append, argRefs_singleton] at this
      by_cases h0 : 0 < resultRefs g q
      · exact .inl h0
      · exact .inr (.inr (by omega))
    · exact .inr (.inl hq)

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

/-! ## The arms from an application's state -/

section ArmsCall

variable {E : RuntimeEnv A} {F : CallFrame} {G R Q : Nat → Prop} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat}

/-- **A tagged scalar's arm**: `DecEach` of the arguments
(`DecEach.globalInv_reads`), each drop's condition from the premise. -/
theorem DecEach.callGlobal {f : Nat} {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c) (hp : IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R Q L (CallState.entry (f :: args) V rd))
    (hE' : EntryOK A F G [f] V' rd') (hd : DecEach args V rd V' rd') :
    ∃ K₂, CallGlobal ext L D (CallState.entry [f] V' rd') (K ++ K₂) ∧
      CallReads R Q L (CallState.entry [f] V' rd') := by
  have hc : ∀ c, argRefs args c ≤ ext c + argRefs (f :: args) c := fun c => by
    rw [argRefs_cons_scalar hp]; omega
  obtain ⟨K₂, -, -, hK₂, hG₂⟩ := DecEach.globalInv_reads (V := V) (Q := Q) hC.inv hC.skips hc
    (fun c hc => by
      have := hQ c hc
      show 1 ≤ ((ext c + argRefs (f :: args) c : Nat) : Int) - (argRefs args c : Int) + ledgerAt L c
      rw [argRefs_cons_scalar hp]; push_cast; omega)
    (fun x hx c o hc ho ht => by
      have hr : (CallState.entry (f :: args) V rd).Reads R c :=
        Reachable.mono_roots (fun q hq => .inl (by
          show 0 < argRefs (f :: args) q
          rw [argRefs_cons_scalar hp]; exact argRefs_pos hq.1 hq.2)) hc
      exact ⟨(hR x hx c hr).1, fun e => (hR x hx c hr).2 e o ho ht⟩) hd
  have h0 : ∀ q, argRefs [f] q = 0 := fun q => by rw [argRefs_cons_scalar hp]; simp [argRefs]
  refine ⟨K₂, CallGlobal.entry_of_wf hE'.wf (hG₂.congr_held fun q => ?_) hK₂, ?_⟩
  · show ext q + argRefs (f :: args) q - argRefs args q = ext q + argRefs [f] q
    rw [argRefs_cons_scalar hp, h0]; omega
  · exact CallReads.next_keeps hC.inv.1 hR
      (fun q hq => hq.elim (fun h => absurd h (by show ¬ 0 < argRefs [f] q; rw [h0]; omega))
        fun h => .root (.inr h))
      (DecEach.keepsBodies hd)

/-- **A release from an application's state** (`ReleaseClosure`, the
saturated and `lean_apply_m`'s arms): an entry state on the fixed
arguments and the arguments, over the invariant, the premise holding
there; the release's conditions from the premise
(`CallGlobal.closureOK`). -/
theorem ReleaseClosure.callGlobal {f : Nat} {args : List Nat} {V V₁ : AllocView}
    {rd rd₁ : ByteReader} {hdr : ObjHdr} {fn ar : Nat} {fixed : List Nat}
    (hG : ∀ g, R g → 0 < ext g) (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    (hI : EntryOK A F G (f :: args) V rd) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R Q L (CallState.entry (f :: args) V rd))
    (hr : ReleaseClosure f V rd V₁ rd₁) :
    EntryOK A F G (fixed ++ args) V₁ rd₁ ∧
      ∃ K₂, CallGlobal ext L D (CallState.entry (fixed ++ args) V₁ rd₁) (K ++ K₂) ∧
        CallReads R Q L (CallState.entry (fixed ++ args) V₁ rd₁) := by
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  obtain ⟨hex, hlive, hdl⟩ := hC.closureOK hG hR hQ (f := f) hf
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨hE₁, -⟩ := ReleaseClosure.entryOK hI hp ho hr
  obtain ⟨o, ho', K₂, hK₂, hG₂⟩ := ReleaseClosure.globalInv_skips (V := V) hC.inv hC.skips hrange
    (show 1 ≤ ext f + argRefs (f :: args) f by omega) hex
    (fun o ho' _ => ⟨hlive o ho', hdl.of_back fun c h => h.of_incEach hrange⟩) hr
  rw [ho] at ho'; cases ho'
  refine ⟨hE₁, K₂, CallGlobal.entry_of_wf hE₁.wf (hG₂.congr_held fun q => ?_) hK₂, ?_⟩
  · exact argRefs_release_held hp args ext q
  · exact CallReads.next_keeps hC.inv.1 hR
      (fun q hq => hq.elim (fun h => entry_reads_closure hp ho h) fun h => .root (.inr h))
      (ReleaseClosure.keepsBodies hr hrange)

/-- **`fix_args` from an application's state**: an entry state on the
fresh closure, over the invariant, the premise holding there. The fresh
closure's references are the old one's fixed arguments and the
arguments, all of which the state read. -/
theorem FixArgs.callGlobal {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader}
    (hG : ∀ g, R g → 0 < ext g) (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    (hI : EntryOK A F G (f :: args) V rd) (hp : ¬ IsScalar f)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R Q L (CallState.entry (f :: args) V rd))
    (hE' : EntryOK A F G [r] V' rd') (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R Q L (CallState.entry [r] V' rd') := by
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  obtain ⟨hex, hlive, hdl⟩ := hC.closureOK hG hR hQ (f := f) hf
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  have hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent := fun c o h =>
    Obj.extent_ge (hI.wf.1.1 c o h).2.1
  have h₀ := h
  obtain ⟨hdr, fn, ar, fixed, ho, hfr, rd₁, -, -, hrel⟩ := h₀
  have hrn : V.heap r = none := hfr.heap_none hext
  have hrf : f ≠ r := fun e => by rw [e, hrn] at ho; cases ho
  have hrs : ¬ IsScalar r := fun hs => by
    have := hfr.2.2.1.2.1; unfold IsScalar at hs; omega
  let obj := fixArgsObj fn ar (fixed ++ args)
  have hrange₁ : ∀ c o, (V.heap.set r obj) c = some o → RcRange o.1.rc := fun c o hc => by
    by_cases e : c = r
    · subst e; simp only [LeanHeap.set, ite_true, Option.some.injEq] at hc; subst hc
      simp only [obj, fixArgsObj]; exact ⟨by decide, by decide⟩
    · simp only [LeanHeap.set, e, ite_false] at hc; exact hrange c o hc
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
  refine ⟨K₂, CallGlobal.entry_of_wf hE'.wf (hG₂.congr_held fun q => ?_) hK₂, ?_⟩
  · show ext q + argRefs (f :: args) q + single r q -
      (args.filter fun w => !decide (IsScalar w)).count q - single f q = ext q + argRefs [r] q
    rw [filter_count_argRefs, argRefs_cons_obj hp, argRefs_singleton]
    simp only [resultRefs, single, hrs, not_false_eq_true, and_true]
    omega
  · have hkb : KeepsBodies (V.heap.set r obj) V'.heap :=
      ReleaseClosure.keepsBodies (V := V.addObj r obj) hrel hrange₁
    refine CallReads.next_of hC.inv.1 hR (fun q hq => ?_) (fun b ob' hb => ?_) (fun c o hc hu => ?_)
    · rcases hq with hq | hq
      · have hq : 0 < argRefs [r] q := hq
        rw [argRefs_singleton] at hq
        by_cases e : q = r
        · subst e; exact .inr hrn
        · simp [resultRefs, e] at hq
      · exact .inl (.root (.inr hq))
    · obtain ⟨ob, hob, he⟩ := hkb.1 b ob' hb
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
    · have hc : V.heap c = some o := hc
      have e : c ≠ r := fun e => by rw [e, hrn] at hc; cases hc
      exact hkb.2 c o (by simp [LeanHeap.set, e, hc]) hu

/-- **An over-application's first call from an application's state**,
in either arm (`OverCall`, the code's run, `OverReturn`): an entry state
on the code's result and the arguments left, over the invariant, the
premise holding there. `lean_apply_m` releases the closure first
(`ReleaseClosure.callGlobal`); `apply_oversat` retires an exclusive one
for the call and frees its block after it, or keeps a shared one over the
call, its fixed arguments retained, and drops it after it, the drop's
condition from the premise at the return. -/
theorem OverCall.callGlobal {rf : Bool} {f g n k : Nat} {args : List Nat}
    {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat} {spec : CodeSpec} (hGR : ∀ q, G q → R q)
    (hG : ∀ g, R g → 0 < ext g) (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    (hI : EntryOK A F G (f :: args) V rd) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R Q L (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → G q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : ∀ F', EntryOK A F' spec.globals (fixed ++ args.take k) V₀ rd₀ →
      spec.Legal E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃) :
    EntryOK A F G (g :: args.drop k) V₃ rd₃ ∧ g < addrSpace ∧
      ∃ K₂, CallGlobal ext L D (CallState.entry (g :: args.drop k) V₃ rd₃) (K ++ K₂) ∧
        CallReads R Q L (CallState.entry (g :: args.drop k) V₃ rd₃) := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨hex, hlive, -⟩ := hC.closureOK hG hR hQ (f := f) hf
  have hc₀ := hcall
  have hr₀ := hret
  cases rf with
  | true =>
    simp only [OverCall, ite_true] at hcall
    simp only [OverReturn, ite_true] at hret
    obtain ⟨rfl, rfl⟩ := hret
    obtain ⟨hE₀, K₁, hC₀, hR₀⟩ := ReleaseClosure.callGlobal hG hQ hI hp ho hC hR hcall
    rw [hsplit] at hE₀ hC₀ hR₀
    obtain ⟨hE₂, hg, -, K₂, -, -, hC₂, hR₂⟩ := CodeCall.globalInv hE₀ hsub hL hpost hGR hG hQ hC₀ hR₀
    exact ⟨hE₂, hg, K₁ ++ K₂, by rwa [List.append_assoc] at hC₂, hR₂⟩
  | false =>
    simp only [OverCall, OverReturn, Bool.false_eq_true, ite_false] at hcall hret
    by_cases h1 : hdr.rc = 1
    · simp only [h1, ↓reduceIte] at hcall hret
      obtain ⟨hn, -, rfl, rfl⟩ := hcall
      obtain ⟨hst, hsrc⟩ := hex _ ho h1
      have hG₀ := OverCall.globalInv_retire (V := V) hC.inv ho h1
        (show 1 ≤ ext f + argRefs (f :: args) f by omega) hst hsrc hc₀
      obtain ⟨hI₀, hnot⟩ := CallInv.retire hI hf ho h1 hn
      have hE₀ : EntryOK A ⟨F.ext, (f, n) :: F.reserved⟩ G
          ((fixed ++ args.take k) ++ args.drop k) (V.retire f n) rd₀ :=
        CallInv.of_held (fun q => by rw [← hsplit]; exact argRefs_release hp args q) hI₀
      have hK₀ : UntrackedSkips (V.retire f n).heap K := hC.skips.keep fun c o hc hu => by
        have hc : V.heap c = some o := hc
        have e : c ≠ f := fun e => by
          rw [e, ho] at hc; cases hc; simp only [h1] at hu; exact absurd hu (by decide)
        simp [AllocView.retire, LeanHeap.erase, e, hc]
      have hC₀ : CallGlobal ext L D
          (CallState.entry ((fixed ++ args.take k) ++ args.drop k) (V.retire f n) rd₀) K :=
        CallGlobal.entry_of_wf hE₀.wf (hG₀.congr_held fun q => by
          rw [← hsplit]; exact argRefs_release_held hp args ext q) hK₀
      have hR₀ : CallReads R Q L
          (CallState.entry ((fixed ++ args.take k) ++ args.drop k) (V.retire f n) rd₀) :=
        CallReads.next_keeps hC.inv.1 hR
          (fun q hq => hq.elim (fun h => entry_reads_closure hp ho (by rw [hsplit]; exact h))
            fun h => .root (.inr h))
          (KeepsBodies.erase (H := V.heap) fun o h => by
            rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide)
      obtain ⟨hE₂, hg, -, K₂, -, -, hC₂, hR₂⟩ := CodeCall.globalInv hE₀ hsub hL hpost hGR hG hQ hC₀ hR₀
      have hG₃ := OverReturn.globalInv_retired hC₂.inv h1 hr₀
      obtain ⟨-, -, rfl, hw⟩ := hret
      have hE₃ := CallInv.unreserve hE₂ hnot hw
      exact ⟨hE₃, hg, K₂, CallGlobal.entry_of_wf hE₃.wf hG₃ hC₂.skips, hR₂.congr rfl rfl⟩
    · simp only [h1, ↓reduceIte] at hcall hret
      have hH : V₀.heap = V.heap.incEach (ObjBody.closure fn ar fixed).refs := by
        rw [hcall.1]; rfl
      obtain ⟨L₃, hI₃, hG₀⟩ := OverCall.globalInv_shared (V := V) hC.inv h1 (hlive _ ho) hc₀
      have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn ar fixed).refs)
        (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hf)) ho hc⟩) hcall
      have hcount : ∀ q, argRefs (f :: args) q + (ObjBody.closure fn ar fixed).refs.count q =
          argRefs ((fixed ++ args.take k) ++ f :: args.drop k) q := fun q => by
        rw [argRefs_append, argRefs_cons_obj hp, argRefs_cons_obj hp, closure_refs_argRefs,
          argRefs_append]
        have := argRefs_append (args.take k) (args.drop k) q
        rw [List.take_append_drop] at this
        omega
      have hE₀ : EntryOK A F G ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀ :=
        CallInv.of_held hcount hI₁
      have hK₀ : UntrackedSkips V₀.heap (K ++ L₃) := by
        rw [hH]; exact (hC.skips.incEach hrange _).append (hI₃.untracked hrange)
      have hC₀ : CallGlobal ext L D
          (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀) (K ++ L₃) :=
        CallGlobal.entry_of_wf hE₀.wf (by
          rw [← List.append_assoc]
          exact hG₀.congr_held fun q => by
            show ext q + argRefs (f :: args) q + _ = _
            rw [Nat.add_assoc, hcount]) hK₀
      have hR₀ : CallReads R Q L
          (CallState.entry ((fixed ++ args.take k) ++ f :: args.drop k) V₀ rd₀) :=
        CallReads.next_keeps hC.inv.1 hR
          (fun q hq => hq.elim (fun h => by
              have h : 0 < argRefs ((fixed ++ args.take k) ++ f :: args.drop k) q := h
              rw [← hcount] at h
              by_cases e : q = f
              · subst e; exact .root (.inl hf)
              · refine entry_reads_closure hp ho ?_
                have := argRefs_release_held (fn := fn) (ar := ar) (fixed := fixed)
                  (e := fun _ => 0) hp args q
                simp only [single, e, ite_false] at this; omega)
            fun h => .root (.inr h))
          (by show KeepsBodies V.heap V₀.heap; rw [hH]; exact KeepsBodies.incEach hrange _)
      obtain ⟨hE₂, hg, -, K₂, -, -, hC₂, hR₂⟩ := CodeCall.globalInv hE₀ hsub hL hpost hGR hG hQ hC₀ hR₀
      have hf₂ : 0 < argRefs (g :: f :: args.drop k) f := argRefs_pos (by simp) hp
      obtain ⟨-, -, hdl₂⟩ := hC₂.closureOK hG hR₂ hQ (f := f) hf₂
      obtain ⟨L₄, hD₄, hG₃⟩ := OverReturn.globalInv_shared (V := V₂) hC₂.inv h1
        (show 1 ≤ ext f + argRefs (g :: f :: args.drop k) f by omega) hdl₂ hr₀
      have hI₃' := (CallStep.inv_drop (s := CallState.entry (g :: f :: args.drop k) V₂ rd₂)
        hE₂ hf₂ hret).1
      have hcount₂ : ∀ q, argRefs (g :: f :: args.drop k) q - single f q =
          argRefs (g :: args.drop k) q := fun q => by
        rw [show g :: f :: args.drop k = [g] ++ f :: args.drop k from rfl,
          show g :: args.drop k = [g] ++ args.drop k from rfl, argRefs_append, argRefs_append,
          argRefs_cons_obj hp]
        omega
      have hE₃ : EntryOK A F G (g :: args.drop k) V₃ rd₃ :=
        CallInv.of_held (fun q => hcount₂ q) hI₃'
      have hK₃ : UntrackedSkips V₃.heap ((K ++ L₃ ++ K₂) ++ L₄) :=
        (hC₂.skips.keep fun c o hc hu => hret.keep_untracked hc hu).append
          (hret.skips_untracked hD₄)
      refine ⟨hE₃, hg, L₃ ++ K₂ ++ L₄, CallGlobal.entry_of_wf hE₃.wf ?_ ?_, ?_⟩
      · have := hG₃.congr_held (held' := fun q => ext q + argRefs (g :: args.drop k) q) fun q => by
          show ext q + argRefs (g :: f :: args.drop k) q - single f q = _
          have : single f q ≤ argRefs (g :: f :: args.drop k) q := by
            by_cases e : q = f
            · subst e; rw [single_self]; exact hf₂
            · rw [single_ne e]; exact Nat.zero_le _
          rw [← hcount₂]; omega
        simpa only [List.append_assoc] using this
      · simpa only [List.append_assoc] using hK₃
      · exact CallReads.next_keeps hC₂.inv.1 hR₂
          (fun q hq => hq.elim (fun h => .root (.inl (by
              show 0 < argRefs (g :: f :: args.drop k) q
              have h : 0 < argRefs (g :: args.drop k) q := h
              rw [← hcount₂] at h; omega)))
            fun h => .root (.inr h))
          hret.keepsBodies

/-- **Application over the global invariant**: every return of an
application, through each arm of `apply.cpp` and at every depth of
over-application, from a state over the invariant on the closure and the
arguments (`CallGlobal`, the WF parts from the sequential invariant)
with the premise (`CallReads`), every callee legal and declaring only
globals among `G`, is a state over the invariant on the result, the
premise holding there. The ledger gains some skips `K₂`, each at an
untracked count after the application (`CallGlobal.skips`): this states
that the invariant is kept, not which skips the application records
(each code's run's are exact, `CodeCall.globalInv`). -/
theorem ApplyAux.callGlobal {S : CodeSpecs} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c) :
    ∀ (fuel : Nat) {F : CallFrame} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → EntryOK A F G (f :: args) V rd →
      CallGlobal ext L D (CallState.entry (f :: args) V rd) K →
      CallReads R Q L (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
        CallReads R Q L (CallState.entry [r] V' rd')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, F, f, r, args, V, V', rd, rd', K, hargs, hI, hC, hR, h => by
    have hseq := (ApplyAux.entryOK hS hSG hpk (fuel + 1) hargs hI h).1
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      exact DecEach.callGlobal hQ hp hC hR hseq hd
    · simp only [ApplyAux, hp, ite_false] at h
      obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
      have hfix : ∀ w ∈ fixed, w < addrSpace := fun w hw =>
        (hI.wf.1.objAt ho).2.1.2.2.2.2.2.1 w (by simpa [ObjBody.fields] using hw)
      have hfa : ∀ k, ∀ w ∈ fixed ++ args.take k, w < addrSpace := fun k w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hfix w hw
        · exact hargs w (List.mem_of_mem_take hw)
      split at h
      · exact FixArgs.callGlobal hG hQ hI hp hC hR hseq h
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        obtain ⟨hE₁, K₁, hC₁, hR₁⟩ := ReleaseClosure.callGlobal hG hQ hI hp ho hC hR hrel
        obtain ⟨-, -, -, K₂, -, -, hC₂, hR₂⟩ := CodeCall.globalInv (l := fixed ++ args) (rest := [])
          (by rw [List.append_nil]; exact hE₁) (hSG fn spec hs)
          (fun F' hE => hS fn spec hs F' _ _ _ (fun w hw => by
            rcases List.mem_append.mp hw with hw | hw
            · exact hfix w hw
            · exact hargs w hw) hE hpre) hpost hGR hG hQ
          (by rw [List.append_nil]; exact hC₁) (by rw [List.append_nil]; exact hR₁)
        exact ⟨K₁ ++ K₂, by rwa [List.append_assoc] at hC₂, hR₂⟩
      · obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        obtain ⟨hE₃, -, K₁, hC₃, hR₃⟩ := OverCall.callGlobal hGR hG hQ hI hp ho hC hR
          (hSG fn spec hs)
          hcall (fun F' hE => hS fn spec hs F' _ _ _ (hfa _) hE hpre) hpost hret
        obtain ⟨K₂, hC', hR'⟩ := ApplyAux.callGlobal hS hSG hpk hGR hG hQ fuel
          (fun w hw => hargs w (List.mem_of_mem_drop hw)) hE₃ hC₃ hR₃ happ
        exact ⟨K₁ ++ K₂, by rwa [List.append_assoc] at hC', hR'⟩

/-- **`Apply` over the global invariant**, from the invariant with the
closure's and the arguments' references among the threads' and the
premise at entry (`CallReads`), the sequential invariant at entry
(`EntryOK`) giving the WF parts (`CallGlobal.entry_of_wf`): every
return leaves the invariant with the result's reference, some skips
appended at untracked counts, and the premise on the result. -/
theorem Apply.globalInv {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F G (f :: args) V rd)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hR : CallReads R Q L (CallState.entry (f :: args) V rd))
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
      CallReads R Q L (CallState.entry [r] V' rd') := by
  obtain ⟨K₂, hC, hR'⟩ := ApplyAux.callGlobal hS hSG hpk hGR hG hQ _ hargs hI
    (CallGlobal.entry_of_wf hI.wf h hK) hR hap.2
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton], hR'⟩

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

section Thunks

variable {E : RuntimeEnv A} {F : CallFrame} {G R Q : Nat → Prop} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat}

/-- **Forcing a thunk over the global invariant** (`ThunkForce`), from a
state on no tokens over the invariant with the premise, the thunk among
the roots `R` (a reference the caller keeps, which no entry discounts
and the forcing cannot release): its closure slot cleared passes the
closure's reference to the application (`GlobalInv.setBody_thunk`), the
application keeps the invariant and the premise (`ApplyAux.callGlobal`),
and the result's reference passes to the thunk's value slot. The value
is one the call reads, through the thunk. -/
theorem ThunkForce.callGlobal {S : CodeSpecs} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t)) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R Q L (CallState.entry [] V rd))
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [] V' rd') (K ++ K₂) ∧
      CallReads R Q L (CallState.entry [] V' rd') ∧
      (¬ IsScalar r → (CallState.entry [] V' rd').Reads R r) := by
  have hseq := (ThunkForce.entryOK hS hSG hpk hI hst h).1
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  have hV := hI.wf
  -- the sequential entry of the application (`ThunkForce.entryOK`)
  have hwf₁ : (V.setThunk t hdr size 0 0).WF A rd₁ := hV.clearThunkSlot ht hw1 hz1
  have hst₁ : DropStorage V (· ∈ (ObjBody.sealed .thunk size [0, c]).refs) := fun x hx =>
    hst x (hx.lift (P := Reachable V.heap (· = t)) (fun q hq => .edge (.root rfl) ht hq)
      fun _ _ _ ha hb hp => .edge hp ha hb)
  have hI₁ := CallInv.replaceBody (b' := .sealed .thunk size [0, 0])
    (hI : CallInv A F G ⟨V, rd, argRefs [], [], []⟩) ht hwf₁ id (fun q => by simp [ObjBody.refs]) hst₁
  have hE₁ : EntryOK A F G [c, box 0] (V.setThunk t hdr size 0 0) rd₁ :=
    CallInv.of_held (fun q => by
      rw [thunk_closure_refs hc0, thunk_empty_refs, argRefs_nil, List.count_nil]; omega) hI₁
  have hargs : ∀ w ∈ [box 0], w < addrSpace := fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega
  have hA := ApplyAux.entryOK hS hSG hpk _ hargs hE₁ happ.2
  have hI₂ : EntryOK A F G [r] V₂ rd₂ := hA.1
  have hr0 : ¬ IsScalar r → r ≠ 0 := fun hns e => by
    have hl := hI₂.held_live r (show 0 < argRefs [r] r by simp [argRefs, hns])
    subst e
    simp only [LeanHeap.Live] at hl
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hl
    exact (hI₂.wf.1.objAt ho).1.1 rfl
  -- the closure slot cleared
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hnosrc : ∀ x ∈ L ++ K, x.src ≠ some t := hC.skips.no_src fun x hx => (hR x hx t htR).1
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
  have hC₁ : CallGlobal ext L D (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) K :=
    CallGlobal.entry_of_wf hE₁.wf hG₁ hK₁
  have hR₁ : CallReads R Q L (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) := by
    refine CallReads.next_of hC.inv.1 hR (fun q hq => ?_) (fun b ob' hb => ?_)
      (untracked_keep_setBody (H := V.heap) ht _)
    · rcases hq with hq | hq
      · obtain ⟨rfl, hm⟩ := hcmem q hq
        exact .inl (.edge htR ht hm)
      · exact .inl (.root (.inr hq))
    · have hb : (V.heap.set t (hdr, .sealed .thunk size [0, 0])) b = some ob' := hb
      by_cases e : b = t
      · subst e
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb
        subst hb
        exact .inr fun _ hm => by simp [ObjBody.refs] at hm
      · simp only [LeanHeap.set, e, ite_false] at hb
        exact .inl ⟨ob', hb, rfl⟩
  -- the application
  obtain ⟨K₂, hC₂, hR₂⟩ := ApplyAux.callGlobal hS hSG hpk hGR hG hQ _ hargs hE₁ hC₁ hR₁ happ.2
  -- the value stored
  have htR₂ : (CallState.entry [r] V₂ rd₂).Reads R t := .root (.inr hRt)
  have hnosrc₂ : ∀ x ∈ L ++ (K ++ K₂), x.src ≠ some t :=
    hC₂.skips.no_src fun x hx => (hR₂ x hx t htR₂).1
  have hG₃ : GlobalInv (V₂.setThunk t hdr₂ size r 0) (fun q => ext q + argRefs [] q)
      (L ++ (K ++ K₂)) D :=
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
  refine ⟨K₂, CallGlobal.entry_of_wf hseq.wf hG₃ (UntrackedSkips.setBody (H := V₂.heap)
    hC₂.skips ht2 _), ?_, fun hns => ?_⟩
  · refine CallReads.next_of hC₂.inv.1 hR₂ (fun q hq => ?_) (fun b ob' hb => ?_)
      (untracked_keep_setBody (H := V₂.heap) ht2 _)
    · rcases hq with hq | hq
      · exact absurd hq (by simp [CallState.entry, argRefs])
      · exact .inl (.root (.inr hq))
    · have hb : (V₂.heap.set t (hdr₂, .sealed .thunk size [r, 0])) b = some ob' := hb
      by_cases e : b = t
      · subst e
        simp only [LeanHeap.set, ite_true, Option.some.injEq] at hb
        subst hb
        refine .inr fun q hm => ?_
        obtain ⟨rfl, hns⟩ := hrefs q hm
        exact .root (.inl (by simp [CallState.entry, argRefs, hns]))
      · simp only [LeanHeap.set, e, ite_false] at hb
        exact .inl ⟨ob', hb, rfl⟩
  · refine .edge (.root (.inr hRt)) (o := (hdr₂, .sealed .thunk size [r, 0]))
      (show V₂.heap.set t _ t = _ by simp [LeanHeap.set]) ?_
    simp [ObjBody.refs, hns, hr0 hns]

/-- **`lean_thunk_get` over the global invariant**: a forced thunk's
value read with no effect, an unforced one forced
(`ThunkForce.callGlobal`). The value is one the call reads, through the
thunk. -/
theorem ThunkGetAny.callGlobal {S : CodeSpecs} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t)) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R Q L (CallState.entry [] V rd))
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [] V' rd') (K ++ K₂) ∧
      CallReads R Q L (CallState.entry [] V' rd') ∧
      (¬ IsScalar r → (CallState.entry [] V' rd').Reads R r) := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.callGlobal hS hSG hpk hGR hG hQ hI hst hRt hC hR h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨hdr', size', c', hth', hr0, hV', hrd'⟩ := h
    subst V' rd'
    rw [hth] at hth'
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sealed.injEq, List.cons.injEq] at hth'
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hth'
    refine ⟨[], by rw [List.append_nil]; exact hC, hR, fun hns => ?_⟩
    exact .edge (.root (.inr hRt)) hth (by simp [ObjBody.refs, hns, hr0])

/-- **`lean_thunk_get_own` over the global invariant**: `lean_thunk_get`
(`ThunkGetAny.callGlobal`), then `lean_inc` of the value, one the call
reads, so not being deleted (`GlobalInv.incRefN_skips`): the call gains
the result's reference, the ledger the increment's skips, at an untracked
count. -/
theorem ThunkGetOwn.callGlobal {S : CodeSpecs} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t)) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R Q L (CallState.entry [] V rd))
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R Q L (CallState.entry [r] V' rd') := by
  have hseq := ThunkGetOwn.entryOK hS hSG hpk hI hst h
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨K₁, hC₁, hR₁, hrR⟩ := ThunkGetAny.callGlobal hS hSG hpk hGR hG hQ hI hst hRt hC hR hget
  by_cases hs : IsScalar r
  · simp only [Inc, hs, ite_true] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    have e : ∀ q, argRefs [r] q = 0 := fun q => by rw [argRefs_cons_scalar hs, argRefs_nil]
    refine ⟨K₁, CallGlobal.entry_of_wf hseq.wf (hC₁.inv.congr_held fun q => ?_) hC₁.skips,
      hR₁.of_roots rfl fun q hq => hq.imp (fun h => absurd h (by
        show ¬ 0 < argRefs [r] q; rw [e]; omega)) id⟩
    show ext q + argRefs [] q = ext q + argRefs [r] q
    rw [e, argRefs_nil]
  · simp only [Inc, hs, ite_false] at hinc
    have hra : ∀ o, V₁.heap r = some o → RcRange o.1.rc := fun o ho => (hC₁.objs r o ho).1
    obtain ⟨o, ho, hH, hK₂, hG₂⟩ := GlobalInv.incRefN_skips (V := V₁) hC₁.inv hC₁.skips
      (hC₁.not_mem_D hG hR₁ (hrR hs)) hra hinc
    refine ⟨K₁ ++ _, CallGlobal.entry_of_wf hseq.wf ?_ (by simpa only [List.append_assoc] using hK₂),
      ?_⟩
    · have := hG₂.congr_held (held' := fun q => ext q + argRefs [r] q) fun q => by
        show ext q + argRefs [] q + (if q = r then 1 else 0) = _
        rw [argRefs_nil, argRefs_singleton]
        simp only [resultRefs, hs, not_false_eq_true, and_true]; omega
      simpa only [List.append_assoc] using this
    · refine CallReads.next_of hC₁.inv.1 hR₁ (fun q hq => ?_) (fun b ob' hb => ?_)
        (fun c oc hc hu => by rw [show (CallState.entry [r] V' rd').view.heap = _ from hH]
                              exact setRc_incRefN_keep (n := 1) ho (hra o ho) c oc hc hu)
      · rcases hq with hq | hq
        · have hq : 0 < argRefs [r] q := hq
          rw [argRefs_singleton] at hq
          by_cases e : q = r
          · subst e; exact .inl (hrR hs)
          · simp [resultRefs, e] at hq
        · exact .inl (.root (.inr hq))
      · have hb : V₁.heap.setRc r (LeanObjectModel.incRefN o.1.rc 1) b = some ob' := by
          rw [← hH]; exact hb
        refine .inl ?_
        by_cases e : b = r
        · subst e
          simp only [LeanHeap.setRc, ite_true, ho, Option.map_some, Option.some.injEq] at hb
          exact ⟨o, ho, by rw [← hb]⟩
        · simp only [LeanHeap.setRc, e, ite_false] at hb
          exact ⟨ob', hb, rfl⟩

/-! ## From the global invariant at entry -/

/-- **Forcing a thunk from the global invariant**: the invariant at
entry, with the earlier skips at untracked counts and the premise
(`CallReads`), the sequential invariant at entry giving the WF parts
(`CallGlobal.entry_of_wf`); every return leaves the invariant with the
references outside the call as they were (the value's reference is the
thunk's, the value returned borrowed), and the premise. The thunk's
reach is in a drop's domain (`DropStorage`), a premise beside `EntryOK`;
`ThunkForce` is the forcing by one thread, so a shared thunk, whose
forcing may mark the value or wait on another forcer, is outside it
(`ThunkForcePre`'s `Unshared`). -/
theorem ThunkForce.globalInv {S : CodeSpecs} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t)) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hR : CallReads R Q L (CallState.entry [] V rd))
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧ GlobalInv V' ext (L ++ (K ++ K₂)) D ∧
      CallReads R Q L (CallState.entry [] V' rd') := by
  obtain ⟨K₂, hC, hR', -⟩ := ThunkForce.callGlobal hS hSG hpk hGR hG hQ hI hst hRt
    (CallGlobal.entry_of_wf hI.wf (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK) hR hf
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [] q = ext q; rw [argRefs_nil, Nat.add_zero], hR'⟩

/-- **`lean_thunk_get_own` from the global invariant**: as
`ThunkForce.globalInv`; every return leaves the invariant with the
result's reference among the threads'. -/
theorem ThunkGetOwn.globalInv {S : CodeSpecs} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable)
    (hGR : ∀ q, G q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hQ : ∀ c, Q c → 1 ≤ (ext c : Int) + ledgerAt L c)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t)) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hR : CallReads R Q L (CallState.entry [] V rd))
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
      CallReads R Q L (CallState.entry [r] V' rd') := by
  obtain ⟨K₂, hC, hR'⟩ := ThunkGetOwn.callGlobal hS hSG hpk hGR hG hQ hI hst hRt
    (CallGlobal.entry_of_wf hI.wf (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK) hR hg
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton], hR'⟩

end Thunks

end LeanObjectModel
