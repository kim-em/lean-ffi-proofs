/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ApplyGlobalX

/-!
# Thunks over the global invariant with ref exchanges (REFST-APPLY-2b)

The thunk chain of `ApplyGlobal.lean` and `GlobalFrame.lean` (`ThunkForce`,
`ThunkGetAny`, `ThunkGetOwn`) for a table legal at the layout with
exchanges admitted (`CodeSpecs.LegalLaidX`), each code's exchanges under
`ApplyGlobalX.lean`'s devices, unchanged: the invariant, the full frame
off the thunk, the cut frame off the thunk at the entry's refs, and the
representation forms. The forcing's application runs at the cleared view
on the base ledger with no resets, so the application layer's forms with
exchanges (`ApplyAux.callGlobal_eventsX`, `ApplyAux.globalFrame_ledgerX`,
`ApplyAux.frameCutFromX`) apply there with `Rs := []`.

- **The premises are the merged forms'**, `CodeSpecs.LegalLaid` read as
  `CodeSpecs.LegalLaidX`, with the Kept device (`CodeSpecs.SwapsKeepKept`)
  on every form but the `_or` forms' exchange-free disjunct, and the frame
  device (`CodeSpecs.SwapsUnprotectedLaid`) on the full frames only. As in
  the merged forms, each is asked whether or not the thunk is forced; on a
  forced thunk no code runs, so the code-running premises (the table's
  legality, `E.Packable`, the globals among the roots, the base bound and
  the devices) go unused there, and so does `ThunkKeptOff`, which
  constrains only an unforced thunk. Forms asking the code-running
  premises only of an unforced thunk, for the merged and these forms, are
  THUNK-GLOBAL-W's (owner REFST).
- **The cut frames** conclude `HeapFrameCut (IsRefAt V.heap)
  (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap)`: forcing goes
  through `ThunkForce.heapFrameCutX`. The footprint premise excluding the
  entry's refs appears only on the `_cut` representation forms and the
  cut disjunct of the `_or` forms.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

section ThunkX

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat} {resv : List (Nat × Nat)}

/-! ### The application at the cleared view -/

/-- **Application with ref exchanges over the global invariant, on the
base ledger** (`ApplyAux.callGlobal_eventsX` with no resets), in the
merged form's shape (`ApplyAux.callGlobal_events`): the premise after
the call on the ledger with its resets. -/
theorem ApplyAux.callGlobal_events_nilX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (fuel : Nat) {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {K : List InFlight}
    (hargs : ∀ w ∈ args, w < addrSpace) (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h : ApplyAux S E fuel f args V rd (.ok (r, V', rd'))) :
    (r = f ∨ r < addrSpace) ∧
      ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
        CallGlobal ext (L ++ R₂) D (CallState.entry [r] V' rd') (K ++ K₂) ∧
        CallReads R B (L ++ R₂) D (CallState.entry [r] V' rd') ∧
        (CallState.entry [r] V' rd').ReadsLaid A R resv ∧
        ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  have hC' : CallGlobal ext (L ++ []) D (CallState.entry (f :: args) V rd) K := by
    rw [List.append_nil]; exact hC
  obtain ⟨hrc, R₂, K₂, hU, hz, hC₂, hR₂, hW₂, hk⟩ :=
    ApplyAux.callGlobal_eventsX hS hpk hSG hG hB hsw fuel (Rs := []) hargs hW hC'
      (UntrackedResets.nil _) hR h
  rw [List.nil_append] at hU hC₂
  exact ⟨hrc, R₂, K₂, hU, hz, hC₂, hR₂.resets hU, hW₂, hk⟩

/-- **Application with ref exchanges keeps the frame, on the base
ledger** (`ApplyAux.globalFrame_ledgerX` with no resets). -/
theorem ApplyAux.globalFrame_nilX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    (fuel : Nat) {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {K : List InFlight}
    (hargs : ∀ w ∈ args, w < addrSpace) (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (hC : CallGlobal ext L D (CallState.entry (f :: args) V rd) K)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (h : ApplyAux S E fuel f args V rd (.ok (r, V', rd'))) :
    GlobalFrame ext L resv V rd V' rd' :=
  ApplyAux.globalFrame_ledgerX hS hpk hSG hG hB hsw hKu fuel (Rs := []) hargs hW
    (by rw [List.append_nil]; exact hC) (UntrackedResets.nil _) hR h

/-! ### The invariant -/

/-- **Forcing a thunk with ref exchanges over the global invariant** (`ThunkForce.callGlobal_events` over `CodeSpecs.LegalLaidX`), every callee meeting the Kept device on `L`: the application at the cleared view by `ApplyAux.callGlobal_events_nilX`. -/
theorem ThunkForce.callGlobal_eventsX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
  obtain ⟨hrc, R₂, K₂, hF₂, hz₂, hC₂, hR₂, hW₂, -⟩ := ApplyAux.callGlobal_events_nilX hS hpk hSG hG hB hsw _ hargs hW₁ hC₁ hR₁ happ.2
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

/-- **Forcing a thunk with ref exchanges over the global invariant**, the resets in skips' place (`ThunkForce.callGlobal` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkForce.callGlobalX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
    ThunkForce.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂, hr⟩

/-- **`lean_thunk_get` with ref exchanges over the global invariant** (`ThunkGetAny.callGlobal_events` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetAny.callGlobal_eventsX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
    exact ThunkForce.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨hdr', size', c', hth', hr0, hV', hrd'⟩ := h
    subst V' rd'
    rw [hth] at hth'
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sealed.injEq, List.cons.injEq] at hth'
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hth'
    refine ⟨[], [], UntrackedResets.nil _, fun _ => rfl, by simpa using hC, by simpa using hR, hW, fun hns => ?_⟩
    exact .edge (.root (.inr hRt)) hth (by simp [ObjBody.refs, hns, hr0])

/-- **`lean_thunk_get` with ref exchanges over the global invariant**, the resets in skips' place (`ThunkGetAny.callGlobal` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetAny.callGlobalX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
    ThunkGetAny.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂, hr⟩

/-- **`lean_thunk_get_own` with ref exchanges over the global invariant** (`ThunkGetOwn.callGlobal_events` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetOwn.callGlobal_eventsX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
  obtain ⟨R₁, K₁, hF₁, hz₁, hC₁, hR₁, hW₁, hrR⟩ := ThunkGetAny.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff hget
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

/-- **`lean_thunk_get_own` with ref exchanges over the global invariant**, the resets in skips' place (`ThunkGetOwn.callGlobal` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetOwn.callGlobalX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, CallGlobal ext L D (CallState.entry [r] V' rd') (K ++ K₂) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨R₂, K₂, hU₂, -, hC₂, hR₂, hW₂⟩ :=
    ThunkGetOwn.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff h
  obtain ⟨K', -, hC'⟩ := hC₂.pad_resets hU₂
  exact ⟨K₂ ++ K', by rwa [List.append_assoc] at hC', hR₂.of_resets hU₂, hW₂⟩

/-- **Forcing a thunk with ref exchanges from the global invariant** (`ThunkForce.globalInv_events` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkForce.globalInv_eventsX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
  obtain ⟨R₂, K₂, hF, hz, hC, hR', hW', -⟩ := ThunkForce.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf
  refine ⟨R₂, K₂, hF, hz, hC.skips, ?_, fun c o h => (hC.objs c o h).1, hR', hW'⟩
  have := hC.inv.congr_held (held' := ext) fun q => by
    show ext q + argRefs [] q = ext q; rw [argRefs_nil, Nat.add_zero]
  rwa [List.append_assoc] at this

/-- **Forcing a thunk with ref exchanges from the global invariant**, the resets in skips' place (`ThunkForce.globalInv` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkForce.globalInvX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧ GlobalInv V' ext (L ++ (K ++ K₂)) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B L D (CallState.entry [] V' rd') ∧ (CallState.entry [] V' rd').ReadsLaid A R resv := by
  obtain ⟨K₂, hC, hR', hW', -⟩ := ThunkForce.callGlobalX hS hpk hSG hG hB hsw hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [] q = ext q; rw [argRefs_nil, Nat.add_zero],
    fun c o h => (hC.objs c o h).1, hR', hW'⟩

/-- **`lean_thunk_get_own` with ref exchanges from the global invariant** (`ThunkGetOwn.globalInv_events` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetOwn.globalInv_eventsX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
  obtain ⟨R₂, K₂, hF, hz, hC, hR', hW'⟩ := ThunkGetOwn.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hg
  refine ⟨R₂, K₂, hF, hz, hC.skips, ?_, fun c o h => (hC.objs c o h).1, hR', hW'⟩
  have := hC.inv.congr_held (held' := fun q => ext q + resultRefs r q) fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton]
  rwa [List.append_assoc] at this

/-- **`lean_thunk_get_own` with ref exchanges from the global invariant**, the resets in skips' place (`ThunkGetOwn.globalInv` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetOwn.globalInvX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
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
  obtain ⟨K₂, hC, hR', hW'⟩ := ThunkGetOwn.callGlobalX hS hpk hSG hG hB hsw hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hg
  exact ⟨K₂, hC.skips, hC.inv.congr_held fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton], fun c o h => (hC.objs c o h).1, hR', hW'⟩

/-! ### The full frame off the thunk -/

/-- **Forcing a thunk with ref exchanges keeps the caller's part off the thunk** (`ThunkForce.globalFrame` over `CodeSpecs.LegalLaidX`), every callee meeting the Kept device and the frame device on `L`: the application's full frame at the cleared view by `ApplyAux.globalFrame_nilX`. -/
theorem ThunkForce.globalFrameX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hcA : c < addrSpace :=
    (hW.objAt htR ht).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])
  have hsz : size = 24 := (hW.objAt htR ht).2.1.2.2.2.2.2.2.2.2.1
  have hargs : ∀ w ∈ [box 0], w < addrSpace := fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega
  obtain ⟨X, hX⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hnt : ¬ GlobalProtectedOff t ext L V.heap t := fun h => h.ne rfl
  obtain ⟨hC₁, hR₁, hW₁⟩ := ThunkForce.cleared hG hW hRt hC hR ht hc0 (hoff _ _ _ ht) hw1 hz1
  have hf₁ : HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd
      (V.setThunk t hdr size 0 0) rd₁ :=
    HeapFrame.setThunk hX hres hnt ht (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw1
  have hf₂ := ApplyAux.globalFrame_nilX hS hpk hSG hG hB hsw hKu _ hargs hW₁ hC₁ hR₁ happ.2
  have hsub : ∀ q, GlobalProtectedOff t ext L V.heap q →
      GlobalProtected ext L (V.setThunk t hdr size 0 0).heap q :=
    fun q hq => hq.protected_of (fun y hy => by
      simp [AllocView.setThunk, LeanHeap.set, hy]) 
  have hf₂' := HeapFrame.mono (resv := resv) hsub (fun _ h => h) hf₂
  obtain ⟨-, -, -, -, -, -, -, hW₂, -⟩ := ApplyAux.callGlobal_events_nilX hS hpk hSG hG hB hsw _ hargs hW₁ hC₁ hR₁ happ.2
  obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
  have hf₃ : HeapFrame (GlobalProtectedOff t ext L V.heap) resv V₂ rd₂
      (V₂.setThunk t hdr₂ size r 0) rd' :=
    HeapFrame.setThunk hX₂ (fun b hb => (hW₂.reserved b hb).1) hnt ht2 (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw2
  exact hf₁.trans (hf₂'.trans hf₃)

/-- **`lean_thunk_get` with ref exchanges keeps the caller's part off the thunk** (`ThunkGetAny.globalFrame` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetAny.globalFrameX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
    exact HeapFrame.refl _ _ _ _

/-- **`lean_thunk_get_own` with ref exchanges keeps the caller's part off the thunk** (`ThunkGetOwn.globalFrame` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkGetOwn.globalFrameX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  have hf₁ := ThunkGetAny.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff hget
  obtain ⟨R₂, K₂, -, -, hC₁, -, hW₁, -⟩ := ThunkGetAny.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff hget
  refine hf₁.trans ?_
  by_cases hs : IsScalar r
  · simp only [Inc, hs, ite_true] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    exact HeapFrame.refl _ _ _ _
  · simp only [Inc, hs, ite_false] at hinc
    obtain ⟨X₁, hX₁⟩ := hW₁.laidOff
    refine RcUpdate.heapFrame hX₁ (fun b hb => (hW₁.reserved b hb).1) hinc fun o ho ht => ?_
    cases hl : (rcKind o.1.rc).logical with
    | some _ => rfl
    | none => rw [incRefN_untracked (hC₁.objs _ o ho).1 hl] at ht; cases ht

/-- **Forcing a thunk with ref exchanges keeps the caller's part off it, from the global invariant** (`ThunkForce.globalFrame_inv` over `CodeSpecs.LegalLaidX`). -/
theorem ThunkForce.globalFrame_invX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' :=
  ThunkForce.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf

/-- **`lean_thunk_get_own` with ref exchanges keeps the caller's part
off the thunk, from the global invariant** (`ThunkGetOwn.globalFrame_inv`
over `CodeSpecs.LegalLaidX`); a forced thunk's keeps the whole frame
(`ThunkGetOwn.heapFrame_forced`, no device). REFST-APPLY-2a left
`ThunkGetOwn.globalFrame_inv` with no form with exchanges; this is it. -/
theorem ThunkGetOwn.globalFrame_invX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrame (GlobalProtectedOff t ext L V.heap) resv V rd V' rd' ∧
      ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
        GlobalFrame ext L resv V rd V' rd' := by
  have hC : CallGlobal ext L D (CallState.entry [] V rd) K :=
    CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange
  exact ⟨ThunkGetOwn.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff hg,
    fun _ _ _ _ ht hv => ThunkGetOwn.heapFrame_forced hW hC ht hv hg⟩

/-! ### The cut frame off the thunk -/

/-- **Forcing a thunk with ref exchanges keeps a cut frame off the
thunk, no premise on the exchanged refs** (`ThunkForce.heapFrameCutX` at
the entry's refs): what the references outside keep across the forcing,
reached without passing a ref of the entry heap, keeps its shape off
those refs, the refs among it their ref shape. -/
theorem ThunkForce.globalFrame_cut {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
      V rd V' rd' :=
  ThunkForce.heapFrameCutX hS hpk hSG hG hB hsw (fun _ _ h => h) hW hRt hC hR hoff h

/-- **`lean_thunk_get` with ref exchanges keeps a cut frame off the
thunk**: a forced thunk's value read with no effect; an unforced one
forced (`ThunkForce.globalFrame_cut`). -/
theorem ThunkGetAny.globalFrame_cut {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
      V rd V' rd' := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨-, -, -, -, -, rfl, rfl⟩ := h
    exact HeapFrameCut.refl _ _ _ _ _

/-- **`lean_thunk_get_own` with ref exchanges keeps a cut frame off the
thunk**: `lean_thunk_get` (`ThunkGetAny.globalFrame_cut`), then
`lean_inc` of the value, which writes only its count. -/
theorem ThunkGetOwn.globalFrame_cut {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
      V rd V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  have hf₁ := ThunkGetAny.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff hget
  obtain ⟨R₂, K₂, -, -, hC₁, -, hW₁, -⟩ :=
    ThunkGetAny.callGlobal_eventsX hS hpk hSG hG hB hsw hW hRt hC hR hoff hget
  refine hf₁.trans ?_
  obtain ⟨X₁, hX₁⟩ := hW₁.laidOff
  refine HeapFrame.cut (P' := GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap)
    (fun _ h => h) (fun c o ho => (hX₁.1.ok ho).2) ?_
  by_cases hs : IsScalar r
  · simp only [Inc, hs, ite_true] at hinc
    obtain ⟨rfl, rfl⟩ := hinc
    exact HeapFrame.refl _ _ _ _
  · simp only [Inc, hs, ite_false] at hinc
    refine RcUpdate.heapFrame hX₁ (fun b hb => (hW₁.reserved b hb).1) hinc fun o ho ht => ?_
    cases hl : (rcKind o.1.rc).logical with
    | some _ => rfl
    | none => rw [incRefN_untracked (hC₁.objs _ o ho).1 hl] at ht; cases ht

/-- **Forcing a thunk with ref exchanges keeps a cut frame off it, from
the global invariant** (`ThunkForce.globalFrame_cut`, the entry state
built from the invariant). -/
theorem ThunkForce.globalFrame_inv_cut {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hf : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
      V rd V' rd' :=
  ThunkForce.globalFrame_cut hS hpk hSG hG hB hsw hW hRt
    (CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange) hR hoff hf

/-- **`lean_thunk_get_own` with ref exchanges keeps a cut frame off the
thunk, from the global invariant** (`ThunkGetOwn.globalFrame_cut`); a
forced thunk's keeps the whole frame (`ThunkGetOwn.heapFrame_forced`, no
device). -/
theorem ThunkGetOwn.globalFrame_inv_cut {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    {t r : Nat} {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (h : GlobalInv V ext (L ++ K) D) (hK : UntrackedSkips V.heap K)
    (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hg : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut (IsRefAt V.heap) (GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap) resv
        V rd V' rd' ∧
      ∀ hdr size v c, V.heap t = some (hdr, .sealed .thunk size [v, c]) → v ≠ 0 →
        GlobalFrame ext L resv V rd V' rd' := by
  have hC : CallGlobal ext L D (CallState.entry [] V rd) K :=
    CallGlobal.entry_laid hW (h.congr_held fun q => by
      show ext q = ext q + argRefs [] q; rw [argRefs_nil, Nat.add_zero]) hK hrange
  exact ⟨ThunkGetOwn.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff hg,
    fun _ _ _ _ ht hv => ThunkGetOwn.heapFrame_forced hW hC ht hv hg⟩

end ThunkX

/-! ### Representations kept -/

/-- **A representation the caller holds survives forcing a thunk with ref exchanges** (`ThunkForce.globalFrameX`), the footprint kept across the forcing as in the merged form (`GlobalProtectedOff`). -/
theorem ThunkForce.keeps_repr_globalX {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (ThunkForce.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff h) hfp hx

/-- **And `lean_thunk_get_own` with ref exchanges** (`ThunkGetOwn.globalFrameX`). -/
theorem ThunkGetOwn.keeps_repr_globalX {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (ThunkGetOwn.globalFrameX hS hpk hSG hG hB hsw hKu hW hRt hC hR hoff h) hfp hx

/-- **A representation the caller holds survives forcing a thunk with ref exchanges, no premise on the exchanged refs** (`ThunkForce.globalFrame_cut`), when its footprint lies in what the references outside keep across the forcing reached without passing a ref of the entry heap, off those refs, every callee meeting the Kept device on `L`. `¬ IsRefAt` on the footprint is a sufficient condition that does not inspect the codes' executions, not an exact one (as `Apply.keeps_repr_global_cut`). -/
theorem ThunkForce.keeps_repr_global_cut {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (h : ThunkForce S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a →
      GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap a ∧ ¬ IsRefAt V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrameCut.keeps_repr (ThunkForce.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff h) hfp hx

/-- **And `lean_thunk_get_own` with ref exchanges, no premise on the exchanged refs** (`ThunkGetOwn.globalFrame_cut`). -/
theorem ThunkGetOwn.keeps_repr_global_cut {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a →
      GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap a ∧ ¬ IsRefAt V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrameCut.keeps_repr (ThunkGetOwn.globalFrame_cut hS hpk hSG hG hB hsw hW hRt hC hR hoff h) hfp hx

/-- **A representation the caller holds survives forcing a thunk of a table legal with exchanges admitted**, by either route: the cut one (`ThunkForce.keeps_repr_global_cut`: the Kept device, the footprint in the cut part off the entry's refs) or the exchange-free one (the table legal at the layout, `CodeSpecs.LegalLaid`, with the merged form's footprint, `ThunkForce.keeps_repr_global`). Neither disjunct is exact (as `Apply.keeps_repr_global_or`). -/
theorem ThunkForce.keeps_repr_global_or {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd')))
    (hor : (CodeSpecs.SwapsKeepKept (A := A) S B L D ∧ ∀ a, Footprint V.heap w a →
      GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap a ∧ ¬ IsRefAt V.heap a) ∨
      (CodeSpecs.LegalLaid E S ∧ ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a))
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  rcases hor with ⟨hsw, hfp⟩ | ⟨hL, hfp⟩
  · exact ThunkForce.keeps_repr_global_cut hS hpk hSG hG hB hW hRt hC hR hoff hsw h hfp hx
  · exact ThunkForce.keeps_repr_global hL hpk hSG hG hB hW hRt hC hR hoff h hfp hx

/-- **And `lean_thunk_get_own`, by either route** (`ThunkGetOwn.keeps_repr_global_cut`, `ThunkGetOwn.keeps_repr_global`). -/
theorem ThunkGetOwn.keeps_repr_global_or {α : Type} [LeanRepr α] [LeanRepr.Local α]
    {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {t r w : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd')))
    (hor : (CodeSpecs.SwapsKeepKept (A := A) S B L D ∧ ∀ a, Footprint V.heap w a →
      GlobalProtectedOffCut (IsRefAt V.heap) t ext L V.heap a ∧ ¬ IsRefAt V.heap a) ∨
      (CodeSpecs.LegalLaid E S ∧ ∀ a, Footprint V.heap w a → GlobalProtectedOff t ext L V.heap a))
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  rcases hor with ⟨hsw, hfp⟩ | ⟨hL, hfp⟩
  · exact ThunkGetOwn.keeps_repr_global_cut hS hpk hSG hG hB hW hRt hC hR hoff hsw h hfp hx
  · exact ThunkGetOwn.keeps_repr_global hL hpk hSG hG hB hW hRt hC hR hoff h hfp hx

end LeanObjectModel
