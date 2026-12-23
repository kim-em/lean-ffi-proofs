/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.GlobalFrame

/-!
# Application over the global invariant with ref exchanges (REFST-APPLY-2)

The code layer of `SCallPostX` (`GlobalFrame.lean`, REFST-APPLY-1) over
the global invariant: an application of a table legal at the layout with
exchanges admitted (`CodeSpecs.LegalLaidX`), each code's exchanges under
the devices below, stated at the callee's actual entry.

- **The devices** (untrusted, docs/TRUST.md's list beside
  `RefSwapKeepsKept`): `CodeSpecs.SwapsKeepKept S B L D`, that each
  exchange of each code keeps every kept target kept on the caller's
  base ledger `L` (`RefSwapKeepsKept`); `CodeSpecs.SwapsUnprotectedLaid
  S B L D`, that no ref a code exchanges is one the references outside it
  keep (`GlobalProtected`); and the sequential `CodeSpecs.SwapsUnprotected
  S`. The first two are their codes' entry forms
  (`CodeSpec.SwapsKeepKeptAt`, `CodeSpec.SwapsUnprotectedLaidAt`) at
  every entry, each its outcome form (`CodeSpec.SwapsKeepKeptOn`,
  `CodeSpec.SwapsUnprotectedLaidOn`) on every outcome. Each quantifies over the admissible callee context the
  proofs use (`CallGlobal ∧ CallReads` with the bounds, the code's
  globals among the roots and the layout; `EntryOK` sequentially), not
  over raw states, where the frame device is unsatisfiable. Each holds of
  a table whose codes exchange nothing (`CodeSpecs.OpsOnly`).
- **Which form each layer takes.** A code's call (`CodeCall`) takes its
  execution's exchanges at its entry; an over-application's first call
  (`OverCall`) takes the outcome forms at the callee's entry, the view
  after the release, the retirement or the increments, which its arms
  supply the context for, on the call's return to the arguments left; `ApplyAux` and `Apply`, whose callees' entries
  are not known to their callers, take the table devices.
- **The resets.** An over-application's later calls run over the ledger
  with the earlier calls' resets `Rs` at untracked counts; the wrappers
  thread `Rs` beside the base ledger `L`, `CallGlobal` over `L ++ Rs` and
  the premise and the devices on `L` (`IRun.callGlobal_readsX`'s form).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## The devices -/

/-- **A code's exchanges keep every kept target kept at an entry, on an
outcome** (a proof device, not trusted): at the entry on `args` from `V`,
`rd`, in every admissible context of a call over the global invariant
(the invariant on the ledger `L` with some resets `Rs` at untracked
counts, the premise on the base `L`, the root and base bounds, the code's
globals among the roots, the layout) and its precondition, every
execution the code admits with the outcome `out` meets
`RefSwapKeepsKept B L D` at each of its exchanges. The context is every
admissible one at this entry, with no application's witness. -/
def CodeSpec.SwapsKeepKeptOn (spec : CodeSpec) (B : Nat → Nat) (L : List InFlight) (D : List Nat)
    (args : List Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∀ (R : Nat → Prop) (ext : Nat → Nat) (Rs K : List InFlight) (resv : List (Nat × Nat)),
    (∀ w ∈ args, w < addrSpace) → (∀ g, R g → 0 < ext g) → (∀ q, B q ≤ ext q) →
    CallGlobal ext (L ++ Rs) D (CallState.entry args V rd) K → UntrackedResets V.heap Rs →
    CallReads R B L D (CallState.entry args V rd) → (∀ q, spec.globals q → R q) →
    (CallState.entry args V rd).ReadsLaid A R resv → spec.Pre args V rd →
    ∀ io, spec.Exec args V rd io out →
      CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry args V rd) io.events

/-- **A code's exchanges keep every kept target kept at an entry** (a
proof device, not trusted): `CodeSpec.SwapsKeepKeptOn` on every outcome. -/
def CodeSpec.SwapsKeepKeptAt (spec : CodeSpec) (B : Nat → Nat) (L : List InFlight) (D : List Nat)
    (args : List Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  ∀ out, spec.SwapsKeepKeptOn (A := A) B L D args V rd out

/-- **Each code's exchanges keep every kept target kept** (a proof
device, not trusted): every code of `S` meets `CodeSpec.SwapsKeepKeptAt`
at every entry. It overapproximates the entries an application reaches:
it is every entry meeting the admissible context, with no application's
witness, so the device at the entries of one application alone does not
establish it. -/
def CodeSpecs.SwapsKeepKept (S : CodeSpecs) (B : Nat → Nat) (L : List InFlight) (D : List Nat) :
    Prop :=
  ∀ fn spec, S fn = some spec → ∀ (args : List Nat) (V : AllocView) (rd : ByteReader),
    spec.SwapsKeepKeptAt (A := A) B L D args V rd

/-- **A code exchanges no ref the references outside it keep, at an
entry, on an outcome** (a proof device, not trusted), in the same
admissible context as `CodeSpec.SwapsKeepKeptOn`: the premise of the full
frame with exchanges (`SCallPostX.globalFrame_reads`). -/
def CodeSpec.SwapsUnprotectedLaidOn (spec : CodeSpec) (B : Nat → Nat) (L : List InFlight)
    (D : List Nat) (args : List Nat) (V : AllocView) (rd : ByteReader)
    (out : Outcome (Nat × AllocView × ByteReader)) : Prop :=
  ∀ (R : Nat → Prop) (ext : Nat → Nat) (Rs K : List InFlight) (resv : List (Nat × Nat)),
    (∀ w ∈ args, w < addrSpace) → (∀ g, R g → 0 < ext g) → (∀ q, B q ≤ ext q) →
    CallGlobal ext (L ++ Rs) D (CallState.entry args V rd) K → UntrackedResets V.heap Rs →
    CallReads R B L D (CallState.entry args V rd) → (∀ q, spec.globals q → R q) →
    (CallState.entry args V rd).ReadsLaid A R resv → spec.Pre args V rd →
    ∀ io, spec.Exec args V rd io out →
      ∀ x ∈ CallEvent.refs io.events, ¬ GlobalProtected ext L V.heap x

/-- **A code exchanges no ref the references outside it keep, at an
entry** (a proof device, not trusted): `CodeSpec.SwapsUnprotectedLaidOn`
on every outcome. -/
def CodeSpec.SwapsUnprotectedLaidAt (spec : CodeSpec) (B : Nat → Nat) (L : List InFlight)
    (D : List Nat) (args : List Nat) (V : AllocView) (rd : ByteReader) : Prop :=
  ∀ out, spec.SwapsUnprotectedLaidOn (A := A) B L D args V rd out

/-- **No code exchanges a ref the references outside it keep** (a proof
device, not trusted): every code of `S` meets
`CodeSpec.SwapsUnprotectedLaidAt` at every entry. As with
`CodeSpecs.SwapsKeepKept`, the device at the entries of one application
alone does not establish it. -/
def CodeSpecs.SwapsUnprotectedLaid (S : CodeSpecs) (B : Nat → Nat) (L : List InFlight)
    (D : List Nat) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ (args : List Nat) (V : AllocView) (rd : ByteReader),
    spec.SwapsUnprotectedLaidAt (A := A) B L D args V rd

/-- **No code exchanges a ref its caller's references reach** (a proof
device, not trusted), sequentially: at every entry meeting the call's
invariant (`EntryOK`) and the precondition. -/
def CodeSpecs.SwapsUnprotected (S : CodeSpecs) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ (F : CallFrame) (args : List Nat) (V : AllocView)
    (rd : ByteReader), (∀ w ∈ args, w < addrSpace) → EntryOK A F spec.globals args V rd →
    spec.Pre args V rd → ∀ io out, spec.Exec args V rd io out →
      ∀ x ∈ CallEvent.refs io.events, ¬ Protected F V.heap x

/-! ## Events with no exchange -/

theorem CallEvent.swapsAll_own (P : CallState → RefOp → Nat → CallState → Prop) :
    ∀ (s : CallState) (tr : List CallState), CallEvent.SwapsAll P s (tr.map .own)
  | _, [] => trivial
  | _, t :: tr => CallEvent.swapsAll_own P t tr

theorem CallEvent.refs_own : ∀ (tr : List CallState), CallEvent.refs (tr.map .own) = []
  | [] => rfl
  | _ :: tr => CallEvent.refs_own tr

/-- `CallEvent.SwapsAll` is monotone in its condition. -/
theorem CallEvent.SwapsAll.mono {P Q : CallState → RefOp → Nat → CallState → Prop}
    (h : ∀ s k x t, P s k x t → Q s k x t) :
    ∀ {s : CallState} {evs : List CallEvent}, CallEvent.SwapsAll P s evs →
      CallEvent.SwapsAll Q s evs
  | _, [], _ => trivial
  | _, .own t :: evs, hp => CallEvent.SwapsAll.mono (s := t) (evs := evs) h hp
  | s, .env V rd :: evs, hp => CallEvent.SwapsAll.mono (s := s.withView V rd) (evs := evs) h hp
  | s, .mark _ _ V rd :: evs, hp =>
    CallEvent.SwapsAll.mono (s := s.withView V rd) (evs := evs) h hp
  | _, .refSwap _ _ t :: evs, hp =>
    ⟨h _ _ _ _ hp.1, CallEvent.SwapsAll.mono (s := t) (evs := evs) h hp.2⟩

/-- **A table whose codes exchange nothing meets each device.** -/
theorem CodeSpecs.OpsOnly.swapsKeepKept {S : CodeSpecs} (h : CodeSpecs.OpsOnly S)
    (B : Nat → Nat) (L : List InFlight) (D : List Nat) : CodeSpecs.SwapsKeepKept (A := A) S B L D :=
  fun fn spec hs args V rd out _ _ _ _ _ _ _ _ _ _ _ _ _ _ io hx => by
    obtain ⟨obs, rfl⟩ := h fn spec hs args V rd io out hx
    exact CallEvent.swapsAll_own _ _ _

theorem CodeSpecs.OpsOnly.swapsUnprotectedLaid {S : CodeSpecs} (h : CodeSpecs.OpsOnly S)
    (B : Nat → Nat) (L : List InFlight) (D : List Nat) : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D :=
  fun fn spec hs args V rd out _ _ _ _ _ _ _ _ _ _ _ _ _ _ io hx x hm => by
    obtain ⟨obs, rfl⟩ := h fn spec hs args V rd io out hx
    simp only [CallObs.toI, CallEvent.refs_own] at hm
    cases hm

theorem CodeSpecs.OpsOnly.swapsUnprotected {S : CodeSpecs} (h : CodeSpecs.OpsOnly S) :
    CodeSpecs.SwapsUnprotected (A := A) S :=
  fun fn spec hs _ args V rd _ _ _ io out hx x hm => by
    obtain ⟨obs, rfl⟩ := h fn spec hs args V rd io out hx
    simp only [CallObs.toI, CallEvent.refs_own] at hm
    cases hm

/-- **A table whose codes exchange only refs absent at entry meets the
frame devices**: such a ref is reached by nothing at the entry heap. -/
theorem CodeSpecs.swapsUnprotectedLaid_of_absent {S : CodeSpecs} {B : Nat → Nat}
    {L : List InFlight} {D : List Nat}
    (h : ∀ fn spec, S fn = some spec → ∀ args V rd io out, spec.Exec args V rd io out →
      ∀ x ∈ CallEvent.refs io.events, V.heap x = none) :
    CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D :=
  fun fn spec hs args V rd out _ ext Rs K _ _ _ _ hC hR _ _ _ _ io hx x hm hp => by
    have hn := h fn spec hs args V rd io out hx x hm
    have hst : ∀ y a, L.count (.stale y a) = ((L ++ Rs) ++ K).count (.stale y a) := fun y a => by
      have h0 : Rs.count (.stale y a) = 0 := List.count_eq_zero_of_not_mem fun hm' => by
        have := hR.src hm'; simp [InFlight.src] at this
      rw [count_stale_append hC.skips, List.count_append, h0, Nat.add_zero]
    have hl := GlobalProtected.live hC.inv.1 (fun q => Nat.le_add_right _ _) (hp.congr hst)
    simp [CallState.entry, hn] at hl

theorem CodeSpecs.swapsUnprotected_of_absent {S : CodeSpecs}
    (h : ∀ fn spec, S fn = some spec → ∀ args V rd io out, spec.Exec args V rd io out →
      ∀ x ∈ CallEvent.refs io.events, V.heap x = none) :
    CodeSpecs.SwapsUnprotected (A := A) S :=
  fun fn spec hs F args V rd _ hE _ io out hx x hm hp => by
    have hn := h fn spec hs args V rd io out hx x hm
    have hl := Protected.live hE hp
    simp [LeanHeap.Live, CallState.entry, hn] at hl

/-- **A table whose codes' exchanges take no edge out of their refs
meets the Kept device**, at any ledger (`RefSwapEffect.keepsKept_of_refs`):
a swap between scalar words, a put into an empty slot. -/
theorem CodeSpecs.swapsKeepKept_of_refs {S : CodeSpecs} {B : Nat → Nat} {L : List InFlight}
    {D : List Nat}
    (h : ∀ fn spec, S fn = some spec → ∀ args V rd io out, spec.Exec args V rd io out →
      CallEvent.SwapsAll (fun s k x t => RefSwapEffect A spec.globals k s x t ∧
        ∀ o, s.view.heap x = some o → ∀ o', t.view.heap x = some o' →
          ∀ a, o.2.refs.count a ≤ o'.2.refs.count a) (CallState.entry args V rd) io.events) :
    CodeSpecs.SwapsKeepKept (A := A) S B L D :=
  fun fn spec hs args V rd out _ _ _ _ _ _ _ _ _ _ _ _ _ _ io hx =>
    CallEvent.SwapsAll.mono (fun _ _ _ _ ⟨he, hle⟩ => he.keepsKept_of_refs hle)
      (h fn spec hs args V rd io out hx)

/-- `CallEvent.SwapsAll` of a condition holding everywhere. -/
theorem CallEvent.swapsAll_of {P : CallState → RefOp → Nat → CallState → Prop}
    (h : ∀ s k x t, P s k x t) : ∀ (s : CallState) (evs : List CallEvent), CallEvent.SwapsAll P s evs
  | _, [] => trivial
  | _, .own t :: evs => CallEvent.swapsAll_of h t evs
  | s, .env V rd :: evs => CallEvent.swapsAll_of h (s.withView V rd) evs
  | s, .mark _ _ V rd :: evs => CallEvent.swapsAll_of h (s.withView V rd) evs
  | s, .refSwap k x t :: evs => ⟨h s k x t, CallEvent.swapsAll_of h t evs⟩

/-- **Over the empty ledger, every table meets the Kept device**: no
entry has a target to keep. -/
theorem CodeSpecs.swapsKeepKept_nil (S : CodeSpecs) (B : Nat → Nat) (D : List Nat) :
    CodeSpecs.SwapsKeepKept (A := A) S B [] D :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ io _ =>
    CallEvent.swapsAll_of (fun _ _ _ _ _ he => nomatch he) _ io.events

/-! ## At a code's entry -/

section Code

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat} {resv : List (Nat × Nat)}

/-- The premise at a code's entry on `l` from an application's state on
`l ++ rest`, the tokens of `rest` among its roots. -/
theorem CallReads.frame_entry {l rest : List Nat} {V : AllocView} {rd : ByteReader}
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V rd)) :
    CallReads (fun q => R q ∨ 0 < argRefs rest q) B L D (CallState.entry l V rd) :=
  CallReads.of_roots (t := CallState.entry l V rd) hR rfl fun q hq => by
    show 0 < argRefs (l ++ rest) q ∨ R q
    rw [argRefs_append]
    rcases hq with hq | hq | hq
    · exact .inl (by have : 0 < argRefs l q := hq; omega)
    · exact .inr hq
    · exact .inl (by omega)

/-- **The Kept device at a code's actual entry**: from an application's
state on `l ++ rest` over the ledger with resets `Rs`, the code on `l`
with the tokens of `rest` outside it and their reach among its roots. -/
theorem CodeSpec.SwapsKeepKeptOn.at_call {spec : CodeSpec} {l rest : List Nat} {V₀ : AllocView}
    {rd₀ : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)}
    (hK : spec.SwapsKeepKeptOn (A := A) B L D l V₀ rd₀ out) {Rs : List InFlight}
    (hl : ∀ w ∈ l, w < addrSpace) (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hRs : UntrackedResets V₀.heap Rs) (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hpre : spec.Pre l V₀ rd₀) :
    ∀ io, spec.Exec l V₀ rd₀ io out →
      CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry l V₀ rd₀) io.events :=
  hK (fun q => R q ∨ 0 < argRefs rest q) (fun q => ext q + argRefs rest q) Rs K resv
    hl (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hC.frame_out hRs hR.frame_entry (fun q hq => .inl (hsub q hq))
    (hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb) hpre

/-- **The frame device at a code's actual entry** (as
`CodeSpec.SwapsKeepKeptOn.at_call`). -/
theorem CodeSpec.SwapsUnprotectedLaidOn.at_call {spec : CodeSpec} {l rest : List Nat}
    {V₀ : AllocView} {rd₀ : ByteReader} {out : Outcome (Nat × AllocView × ByteReader)}
    (hK : spec.SwapsUnprotectedLaidOn (A := A) B L D l V₀ rd₀ out)
    {Rs : List InFlight}
    (hl : ∀ w ∈ l, w < addrSpace) (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hRs : UntrackedResets V₀.heap Rs) (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hpre : spec.Pre l V₀ rd₀) :
    ∀ io, spec.Exec l V₀ rd₀ io out → ∀ x ∈ CallEvent.refs io.events,
      ¬ GlobalProtected (fun q => ext q + argRefs rest q) L V₀.heap x :=
  hK (fun q => R q ∨ 0 < argRefs rest q) (fun q => ext q + argRefs rest q) Rs K resv
    hl (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hC.frame_out hRs hR.frame_entry (fun q hq => .inl (hsub q hq))
    (hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb) hpre

/-- **A closure's code with ref exchanges called over the global
invariant** (`CodeCall.globalInv_events` with `CodeSpec.LegalX`), from an
application's state on `l ++ rest` over the ledger `L` with the resets
`Rs` of earlier calls at untracked counts, the premise on `L`: where each
exchange of the code's execution keeps every kept target kept on `L`
(`hsw`, `IRun.callGlobal_readsX`), the state after the return is on the
result and `rest`, the ledger with the run's resets after `Rs`, the
premise on `L` and the layout holding there. -/
theorem CodeCall.globalInv_eventsX {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat} {Rs : List InFlight}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.LegalX E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hRs : UntrackedResets V₀.heap Rs)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hsw : ∀ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) →
      CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry l V₀ rd₀) io.events) :
    g < addrSpace ∧
      ∃ io R₂ K₂, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) ∧
        EventSkips (CallState.entry l V₀ rd₀) io.events R₂ K₂ ∧ (spec.OpsOnly → R₂ = []) ∧
        CallGlobal ext (L ++ (Rs ++ R₂)) D (CallState.entry (g :: rest) V₂ rd₂) (K ++ K₂) ∧
        UntrackedResets V₂.heap (Rs ++ R₂) ∧
        CallReads R B L D (CallState.entry (g :: rest) V₂ rd₂) ∧
        (CallState.entry (g :: rest) V₂ rd₂).ReadsLaid A R resv ∧
        ∀ c o, V₀.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₂.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  obtain ⟨io, hx, hcp⟩ := CodeCall.post_eventsX hW hsub hL hpost hG hB hC (hR.resets hRs)
  obtain ⟨⟨hg, -, t, hrun, hv, hb, hheld, hraw, hresv⟩, hseq, -⟩ := hcp
  have hG₀ : ∀ q, spec.globals q → R q ∨ 0 < argRefs rest q := fun q hq => .inl (hsub q hq)
  obtain ⟨hok, R₂, K₂, hk, hCt, hRs₂, hRt⟩ := hrun.callGlobal_readsX
    (G := fun q => R q ∨ 0 < argRefs rest q) (ext := fun q => ext q + argRefs rest q) hG₀
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hseq (hsw io hx) hR.frame_entry (R := Rs) hC.frame_out hRs
  have hWt := hrun.readsLaidX hG₀ hseq hok (Rs := Rs) hC.frame_out hRs hW'
  have hkt := hrun.keepsUntrackedX hseq hC.frame_out.fresh
  obtain ⟨tv, tb, th, traw, tresv⟩ := t
  simp only at hv hb hheld hraw hresv
  subst hv hb hheld hraw hresv
  have hRg : CallReads R B L D (CallState.entry (g :: rest) tv tb) :=
    hRt.of_roots rfl fun q hq => result_roots_frame hq
  have hk₀ : spec.OpsOnly → R₂ = [] := fun hops => by
    obtain ⟨obs, rfl⟩ := hops _ _ _ _ _ hx
    exact (EventSkips.traceSkips_own hk).1
  refine ⟨hg, io, R₂, K₂, hx, hk, hk₀,
    CallGlobal.entry (hCt.inv.congr_held fun q => ?_) hCt.skips hCt.objs, hRs₂, hRg,
    hWt.mono rfl rfl (fun c hc => hc.mono_roots fun q hq => result_roots_frame hq)
      (fun _ h => by cases h) fun b hb => hWt.reserved b hb, hkt⟩
  show ext q + argRefs rest q + resultRefs g q = ext q + argRefs (g :: rest) q
  rw [show g :: rest = [g] ++ rest from rfl, argRefs_append, argRefs_singleton]; omega

/-- **A closure's code's return with ref exchanges keeps the frame for
the references outside it** (`CodeCall.globalFrame_rest` with
`CodeSpec.LegalX`), when each exchange keeps every kept target kept
(`hsw`) and no exchanged ref is one those references keep at the code's
entry (`hXu`, `IRun.globalFrameX`). -/
theorem CodeCall.globalFrame_restX {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat} {Rs : List InFlight}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.LegalX E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hRs : UntrackedResets V₀.heap Rs)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hsw : ∀ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) →
      CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry l V₀ rd₀) io.events)
    (hXu : ∀ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) → ∀ x ∈ CallEvent.refs io.events,
      ¬ GlobalProtected (fun q => ext q + argRefs rest q) L V₀.heap x) :
    GlobalFrame (fun q => ext q + argRefs rest q) L resv V₀ rd₀ V₂ rd₂ := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  obtain ⟨io, hx, hcp⟩ := CodeCall.post_eventsX hW hsub hL hpost hG hB hC (hR.resets hRs)
  have hsw' := hsw io hx
  have hXu' := hXu io hx
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := hcp
  have hG₀ : ∀ q, spec.globals q → R q ∨ 0 < argRefs rest q := fun q hq => .inl (hsub q hq)
  have hok := (hrun.callGlobal_readsX
    (G := fun q => R q ∨ 0 < argRefs rest q) (ext := fun q => ext q + argRefs rest q) hG₀
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hseq hsw' hR.frame_entry (R := Rs) hC.frame_out hRs).1
  exact (hrun.globalFrameX hG₀ hseq hXu' hok (Rs := Rs) hC.frame_out hRs hW').1

/-- **A closure's code's return with ref exchanges keeps the frame**
(`CodeCall.globalFrame_restX`, for fewer references outside). -/
theorem CodeCall.globalFrameX {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat} {Rs : List InFlight}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.LegalX E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hRs : UntrackedResets V₀.heap Rs)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hsw : ∀ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) →
      CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry l V₀ rd₀) io.events)
    (hXu : ∀ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) → ∀ x ∈ CallEvent.refs io.events,
      ¬ GlobalProtected (fun q => ext q + argRefs rest q) L V₀.heap x) :
    GlobalFrame ext L resv V₀ rd₀ V₂ rd₂ :=
  (CodeCall.globalFrame_restX hW hsub hL hpost hG hB hC hRs hR hsw hXu).mono
    (fun q h => by show 0 < ext q + argRefs rest q; omega) fun _ h => h

/-- **A full frame extends a cut frame carried from an earlier view**:
the slice `P₀`, protected at every heap keeping its shapes off the cut
(`hprot`), is protected at the full frame's start. -/
theorem HeapFrameCut.of_full {X P₀ : Nat → Prop} {Vo V V' : AllocView} {rdo rd rd' : ByteReader}
    (hprot : ∀ H, (∀ c, P₀ c → ¬ X c → SameShape Vo.heap H c) → ∀ c, P₀ c → GlobalProtected ext L H c)
    (hext : ∀ c o, V.heap c = some o → 8 ≤ o.extent)
    (hpre : HeapFrameCut X P₀ resv Vo rdo V rd) (hf : GlobalFrame ext L resv V rd V' rd') :
    HeapFrameCut X P₀ resv Vo rdo V' rd' :=
  hpre.trans (HeapFrame.cut (P := P₀) (fun c hc => hprot _ hpre.shape c hc) hext hf)

/-- **A closure's code's return with ref exchanges keeps a cut frame
carried from an earlier view** (`IRun.globalFrame_cutFrom`): a slice
`P₀` of the objects at `Vo`, protected at every heap keeping its shapes
off the cut `X` (`hprot`), whose refs at `Vo` are in the cut (`hX`),
with the cut frame from `Vo` to the code's entry, keeps it to the
return, where each exchange keeps every kept target kept (`hsw`). No
premise on the exchanged refs: an exchanged receiver in the slice off the
cut would keep its shape from `Vo`, so be a ref there, hence in the cut
(`hX`). -/
theorem CodeCall.frameCutFromX {spec : CodeSpec} {X P₀ : Nat → Prop} {Vo : AllocView}
    {rdo : ByteReader}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat} {Rs : List InFlight}
    (hW : (CallState.entry (l ++ rest) V₀ rd₀).ReadsLaid A R resv)
    (hsub : ∀ q, spec.globals q → R q)
    (hL : (∀ c, (CallState.entry l V₀ rd₀).Reads spec.globals c → V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs l c ≤ 1) →
      (CallState.entry l V₀ rd₀).ReadsLaid A spec.globals [] → spec.LegalX E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (l ++ rest) V₀ rd₀) K)
    (hRs : UntrackedResets V₀.heap Rs)
    (hR : CallReads R B L D (CallState.entry (l ++ rest) V₀ rd₀))
    (hsw : ∀ io, spec.Exec l V₀ rd₀ io (.ok (g, V₂, rd₂)) →
      CallEvent.SwapsAll (RefSwapKeepsKept B L D) (CallState.entry l V₀ rd₀) io.events)
    (hprot : ∀ H, (∀ c, P₀ c → ¬ X c → SameShape Vo.heap H c) → ∀ c, P₀ c → GlobalProtected ext L H c)
    (hX : ∀ x, P₀ x → IsRefAt Vo.heap x → X x)
    (hpre : HeapFrameCut X P₀ resv Vo rdo V₀ rd₀) :
    HeapFrameCut X P₀ resv Vo rdo V₂ rd₂ := by
  have hW' : (CallState.entry l V₀ rd₀).ReadsLaid A (fun q => R q ∨ 0 < argRefs rest q) resv :=
    hW.mono rfl rfl (fun c hc => entry_reads_frame.mp hc) (fun _ h => by cases h)
      fun b hb => hW.reserved b hb
  obtain ⟨io, hx, hcp⟩ := CodeCall.post_eventsX hW hsub hL hpost hG hB hC (hR.resets hRs)
  have hsw' := hsw io hx
  obtain ⟨⟨-, -, t, hrun, rfl, rfl, -⟩, hseq, -⟩ := hcp
  have hG₀ : ∀ q, spec.globals q → R q ∨ 0 < argRefs rest q := fun q hq => .inl (hsub q hq)
  have hok := (hrun.callGlobal_readsX
    (G := fun q => R q ∨ 0 < argRefs rest q) (ext := fun q => ext q + argRefs rest q) hG₀
    (fun q hq => hq.elim (fun h => by have := hG q h; omega) fun h => by omega)
    (fun q => by have := hB q; omega) hseq hsw' hR.frame_entry (R := Rs) hC.frame_out hRs).1
  exact (hrun.globalFrame_cutFrom (ext := fun q => ext q + argRefs rest q) hG₀ (fun _ h => h)
    (fun H hsh c hc => (hprot H hsh c hc).mono fun q h => by show 0 < ext q + argRefs rest q; omega)
    hX hseq hok (Rs := Rs) hC.frame_out hRs hW' hpre).1

end Code

/-! ## Over-application and application -/

section ArmsX

variable {E : RuntimeEnv A} {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat}
  {L K : List InFlight} {D : List Nat} {resv : List (Nat × Nat)}

/-- **An over-application's first call with ref exchanges**
(`OverCall.callGlobal_events` over `CodeSpec.LegalX`), from an
application's state over the ledger `L` with resets `Rs` at untracked
counts, the premise on `L`, the code meeting the Kept device on `L` at
its entry on its return (`CodeSpec.SwapsKeepKeptOn`): the entry state on the code's result
and the arguments left is over the ledger with the code's resets after
`Rs`, the premise on `L` and the layout holding there. -/
theorem OverCall.callGlobal_eventsX {rf : Bool} {f g n k : Nat}
    {args : List Nat} {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} {spec : CodeSpec} {Rs : List InFlight}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (f :: args) V rd) K)
    (hRs : UntrackedResets V.heap Rs)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → R q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : (∀ c, (CallState.entry (fixed ++ args.take k) V₀ rd₀).Reads spec.globals c →
        V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs (fixed ++ args.take k) c ≤ 1) →
      (CallState.entry (fixed ++ args.take k) V₀ rd₀).ReadsLaid A spec.globals [] →
      spec.LegalX E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃)
    (hK : spec.SwapsKeepKeptOn (A := A) B L D (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hl : ∀ w ∈ fixed ++ args.take k, w < addrSpace) (hpre : spec.Pre (fixed ++ args.take k) V₀ rd₀) :
    g < addrSpace ∧
      ∃ R₂ K₂, UntrackedResets V₃.heap (Rs ++ R₂) ∧ (spec.OpsOnly → R₂ = []) ∧
        CallGlobal ext (L ++ (Rs ++ R₂)) D (CallState.entry (g :: args.drop k) V₃ rd₃) (K ++ K₂) ∧
        CallReads R B L D (CallState.entry (g :: args.drop k) V₃ rd₃) ∧
        (CallState.entry (g :: args.drop k) V₃ rd₃).ReadsLaid A R resv ∧
        ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₃.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  have hR' := hR.resets hRs
  have hc₀ := hcall
  have hr₀ := hret
  cases rf with
  | true =>
    simp only [OverCall, ite_true] at hcall
    simp only [OverReturn, ite_true] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hk₀ := (ReleaseClosure.keepsBodies hcall hrange).2
    obtain ⟨K₁, hC₀, hR₀, hW₀⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR' hcall
    rw [hsplit] at hC₀ hR₀ hW₀
    have hRs₀ : UntrackedResets V₀.heap Rs := hRs.mono hk₀
    have hR₀' := hR₀.of_resets hRs₀
    obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, hR₂, hW₂, hk₂⟩ :=
      CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
        fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
    exact ⟨hg, R₂, K₁ ++ K₂, hU₂, hz₂, by simpa only [List.append_assoc] using hC₂, hR₂, hW₂,
      untracked_keep_trans hk₀ hk₂⟩
  | false =>
    simp only [OverCall, OverReturn, Bool.false_eq_true, ite_false] at hcall hret
    by_cases h1 : hdr.rc = 1
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨rfl, rfl, hn, hnot, hC₀, hR₀, hW₀⟩ :=
        OverCall.entry_retire (k := k) hG hB hW hp ho hC hR' h1 hc₀
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', (V.retire f n).heap c = some o' ∧ (rcKind o'.1.rc).logical = none :=
        (KeepsBodies.erase (H := V.heap) fun o h => by
          rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide).2
      have hRs₀ : UntrackedResets (V.retire f n).heap Rs := hRs.mono hk₀
      have hR₀' := hR₀.of_resets hRs₀
      obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, hR₂, hW₂, hk₂⟩ :=
        CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
          fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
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
      obtain ⟨hi, L₃, hC₀, hR₀, hW₀⟩ := OverCall.entry_shared (k := k) hG hB hW hp ho hC hR' h1 hc₀
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₀.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
        rw [hi.1]; exact (KeepsBodies.incEach hrange _).2
      have hRs₀ : UntrackedResets V₀.heap Rs := hRs.mono hk₀
      have hR₀' := hR₀.of_resets hRs₀
      obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, hR₂b, hW₂, hk₂⟩ :=
        CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
          fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
      have hR₂ := hR₂b.resets hU₂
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
      have hU₃ : UntrackedResets V₃.heap (Rs ++ R₂) :=
        hU₂.mono fun c o hc hu => ⟨o, hret.keep_untracked hc hu, hu⟩
      refine ⟨hg, R₂, L₃ ++ K₂ ++ L₄, hU₃, hz₂,
        CallGlobal.entry_laid hW₃ ?_ ?_
        (hret.rcRange fun c o h => (hC₂.objs c o h).1),
        (show CallReads R B (L ++ (Rs ++ R₂)) D (CallState.entry (g :: args.drop k) V₃ rd₃) from
          CallReads.next_keeps hC₂.inv.1 hR₂ hroot₃ hret.keepsBodies fun c o hk ho =>
            hret.keeps_body ho (hC₂.premise_not_exhausts hB hR₂ hf₂ hk)).of_resets hU₃, hW₃,
        untracked_keep_trans hk₀ (untracked_keep_trans hk₂ fun c o hc hu =>
          ⟨o, hret.keep_untracked hc hu, hu⟩)⟩
      · have := hG₃.congr_held (held' := fun q => ext q + argRefs (g :: args.drop k) q) fun q => by
          show ext q + argRefs (g :: f :: args.drop k) q - single f q = _
          have : single f q ≤ argRefs (g :: f :: args.drop k) q := by
            by_cases e : q = f
            · subst e; rw [single_self]; exact hf₂
            · rw [single_ne e]; exact Nat.zero_le _
          rw [← hcount₂]; omega
        simpa only [List.append_assoc] using this
      · simpa only [List.append_assoc] using hK₃

/-- **An over-application's first call with ref exchanges keeps the
frame** (`OverCall.globalFrame` over `CodeSpec.LegalX`), the code
meeting the Kept device and the frame device on `L` at its entry on its
return. -/
theorem OverCall.globalFrameX {rf : Bool} {f g n k : Nat}
    {args : List Nat} {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} {spec : CodeSpec} {Rs : List InFlight}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (f :: args) V rd) K)
    (hRs : UntrackedResets V.heap Rs)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → R q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : (∀ c, (CallState.entry (fixed ++ args.take k) V₀ rd₀).Reads spec.globals c →
        V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs (fixed ++ args.take k) c ≤ 1) →
      (CallState.entry (fixed ++ args.take k) V₀ rd₀).ReadsLaid A spec.globals [] →
      spec.LegalX E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃)
    (hK : spec.SwapsKeepKeptOn (A := A) B L D (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hKu : spec.SwapsUnprotectedLaidOn (A := A) B L D (fixed ++ args.take k) V₀ rd₀
      (.ok (g, V₂, rd₂)))
    (hl : ∀ w ∈ fixed ++ args.take k, w < addrSpace) (hpre : spec.Pre (fixed ++ args.take k) V₀ rd₀) :
    GlobalFrame ext L resv V rd V₃ rd₃ := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨X, hX⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hR' := hR.resets hRs
  have hc₀ := hcall
  have hr₀ := hret
  cases rf with
  | true =>
    simp only [OverCall, ite_true] at hcall
    simp only [OverReturn, ite_true] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hf₁ := (ReleaseClosure.globalFrame hB hW hp hC hR' hcall).congr (count_stale_resets hRs)
    have hk₀ := (ReleaseClosure.keepsBodies hcall hrange).2
    obtain ⟨K₁, hC₀, hR₀, hW₀⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR' hcall
    rw [hsplit] at hC₀ hR₀ hW₀
    have hRs₀ : UntrackedResets V₀.heap Rs := hRs.mono hk₀
    have hR₀' := hR₀.of_resets hRs₀
    exact hf₁.trans (CodeCall.globalFrameX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
      (fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx)
      (fun io hx => hKu.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx))
  | false =>
    simp only [OverCall, OverReturn, Bool.false_eq_true, ite_false] at hcall hret
    by_cases h1 : hdr.rc = 1
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨rfl, rfl, hn, hnot, hC₀, hR₀, hW₀⟩ :=
        OverCall.entry_retire (k := k) hG hB hW hp ho hC hR' h1 hc₀
      obtain ⟨-, -, hnf⟩ := hC.protectedOK hR' hB hf
      have hfree : FreeObject f V rd₀ (.ok (V.freeObj f, rd₀)) := ⟨_, n, ho, hn, rfl, fun _ _ => rfl⟩
      have hf₁ : GlobalFrame ext (L ++ Rs) resv V rd₀ (V.retire f n) rd₀ :=
        HeapFrame.congr_view (V₁ := V.freeObj f) rfl rfl
          (FreeObject.heapFrame hX hres (hnf _ ho h1) hfree)
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', (V.retire f n).heap c = some o' ∧ (rcKind o'.1.rc).logical = none :=
        (KeepsBodies.erase (H := V.heap) fun o h => by
          rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide).2
      have hRs₀ : UntrackedResets (V.retire f n).heap Rs := hRs.mono hk₀
      have hR₀' := hR₀.of_resets hRs₀
      have hf₂ := CodeCall.globalFrameX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
        (fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx)
        (fun io hx => hKu.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hW₂, -⟩ :=
        CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
          fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
      obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
      obtain ⟨hmem, -, rfl, hw⟩ := hret
      have hne : (f, n) ∉ resv := fun hm => hnot (hres _ hm)
      exact (hf₁.congr (count_stale_resets hRs)).trans (hf₂.trans (HeapFrame.writePending hX₂
        (fun b hb => (hW₂.reserved b hb).1) hmem hne (Nat.le_refl _) (Nat.le_refl _) hw rfl rfl))
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨hi, L₃, hC₀, hR₀, hW₀⟩ := OverCall.entry_shared (k := k) hG hB hW hp ho hC hR' h1 hc₀
      have hf₁ : GlobalFrame ext L resv V rd V₀ rd₀ := IncEach.heapFrame hX hres hrange hi
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₀.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
        rw [hi.1]; exact (KeepsBodies.incEach hrange _).2
      have hRs₀ : UntrackedResets V₀.heap Rs := hRs.mono hk₀
      have hR₀' := hR₀.of_resets hRs₀
      have hf₂ := CodeCall.globalFrameX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
        (fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx)
        (fun io hx => hKu.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx)
      obtain ⟨-, -, R₂, K₂, -, -, -, hC₂, hU₂, hR₂, hW₂, -⟩ :=
        CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
          fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
      obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
      have hf₂' : 0 < argRefs (g :: f :: args.drop k) f := argRefs_pos (by simp) hp
      exact hf₁.trans (hf₂.trans ((hC₂.dropFrame (hR₂.resets hU₂) hB hX₂
        (fun b hb => (hW₂.reserved b hb).1) hf₂' hret).congr (count_stale_resets hU₂)))

/-- **An over-application's first call with ref exchanges keeps a cut
frame carried from an earlier view** (`CodeCall.frameCutFromX`; each of
`apply.cpp`'s own steps by its full frame, `HeapFrameCut.of_full`). -/
theorem OverCall.frameCutFromX {X P₀ : Nat → Prop} {Vo : AllocView}
    {rdo : ByteReader} {rf : Bool} {f g n k : Nat}
    {args : List Nat} {V V₀ V₂ V₃ : AllocView} {rd rd₀ rd₂ rd₃ : ByteReader} {hdr : ObjHdr}
    {fn ar : Nat} {fixed : List Nat} {spec : CodeSpec} {Rs : List InFlight}
    (hG : ∀ g, R g → 0 < ext g) (hB : ∀ q, B q ≤ ext q)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv) (hp : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed))
    (hC : CallGlobal ext (L ++ Rs) D (CallState.entry (f :: args) V rd) K)
    (hRs : UntrackedResets V.heap Rs)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsub : ∀ q, spec.globals q → R q)
    (hcall : OverCall rf f hdr fn ar fixed n V rd V₀ rd₀)
    (hL : (∀ c, (CallState.entry (fixed ++ args.take k) V₀ rd₀).Reads spec.globals c →
        V₀.heap.Live c) →
      (∀ c o, V₀.heap c = some o → o.1.rc = 1 → argRefs (fixed ++ args.take k) c ≤ 1) →
      (CallState.entry (fixed ++ args.take k) V₀ rd₀).ReadsLaid A spec.globals [] →
      spec.LegalX E (fixed ++ args.take k) V₀ rd₀)
    (hpost : spec.Post (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hret : OverReturn rf f hdr n rd₀ V₂ rd₂ V₃ rd₃)
    (hK : spec.SwapsKeepKeptOn (A := A) B L D (fixed ++ args.take k) V₀ rd₀ (.ok (g, V₂, rd₂)))
    (hl : ∀ w ∈ fixed ++ args.take k, w < addrSpace) (hpre : spec.Pre (fixed ++ args.take k) V₀ rd₀)
    (hprot : ∀ H, (∀ c, P₀ c → ¬ X c → SameShape Vo.heap H c) → ∀ c, P₀ c → GlobalProtected ext L H c)
    (hXo : ∀ x, P₀ x → IsRefAt Vo.heap x → X x)
    (hfr : HeapFrameCut X P₀ resv Vo rdo V rd) :
    HeapFrameCut X P₀ resv Vo rdo V₃ rd₃ := by
  have hsplit : fixed ++ args = (fixed ++ args.take k) ++ args.drop k := by
    rw [List.append_assoc, List.take_append_drop]
  have hf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  have hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc := fun c o h => (hC.objs c o h).1
  obtain ⟨X', hX⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hR' := hR.resets hRs
  have hc₀ := hcall
  have hr₀ := hret
  cases rf with
  | true =>
    simp only [OverCall, ite_true] at hcall
    simp only [OverReturn, ite_true] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hf₁ := HeapFrameCut.of_full hprot hW.extent_ge hfr
      ((ReleaseClosure.globalFrame hB hW hp hC hR' hcall).congr (count_stale_resets hRs))
    have hk₀ := (ReleaseClosure.keepsBodies hcall hrange).2
    obtain ⟨K₁, hC₀, hR₀, hW₀⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR' hcall
    rw [hsplit] at hC₀ hR₀ hW₀
    have hRs₀ : UntrackedResets V₀.heap Rs := hRs.mono hk₀
    have hR₀' := hR₀.of_resets hRs₀
    exact CodeCall.frameCutFromX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
      (fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx) hprot hXo hf₁
  | false =>
    simp only [OverCall, OverReturn, Bool.false_eq_true, ite_false] at hcall hret
    by_cases h1 : hdr.rc = 1
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨rfl, rfl, hn, hnot, hC₀, hR₀, hW₀⟩ :=
        OverCall.entry_retire (k := k) hG hB hW hp ho hC hR' h1 hc₀
      obtain ⟨-, -, hnf⟩ := hC.protectedOK hR' hB hf
      have hfree : FreeObject f V rd₀ (.ok (V.freeObj f, rd₀)) := ⟨_, n, ho, hn, rfl, fun _ _ => rfl⟩
      have hf₀ : GlobalFrame ext (L ++ Rs) resv V rd₀ (V.retire f n) rd₀ :=
        HeapFrame.congr_view (V₁ := V.freeObj f) rfl rfl
          (FreeObject.heapFrame hX hres (hnf _ ho h1) hfree)
      have hf₁ := HeapFrameCut.of_full hprot hW.extent_ge hfr (hf₀.congr (count_stale_resets hRs))
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', (V.retire f n).heap c = some o' ∧ (rcKind o'.1.rc).logical = none :=
        (KeepsBodies.erase (H := V.heap) fun o h => by
          rw [ho] at h; cases h; show (rcKind hdr.rc).logical.isSome; rw [h1]; decide).2
      have hRs₀ : UntrackedResets (V.retire f n).heap Rs := hRs.mono hk₀
      have hR₀' := hR₀.of_resets hRs₀
      have hf₂ := CodeCall.frameCutFromX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
        (fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx) hprot hXo hf₁
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hW₂, -⟩ :=
        CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
          fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
      obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
      obtain ⟨hmem, -, rfl, hw⟩ := hret
      have hne : (f, n) ∉ resv := fun hm => hnot (hres _ hm)
      exact HeapFrameCut.of_full hprot hW₂.extent_ge hf₂ (HeapFrame.writePending hX₂
        (fun b hb => (hW₂.reserved b hb).1) hmem hne (Nat.le_refl _) (Nat.le_refl _) hw rfl rfl)
    · simp only [h1, ↓reduceIte] at hret
      obtain ⟨hi, L₃, hC₀, hR₀, hW₀⟩ := OverCall.entry_shared (k := k) hG hB hW hp ho hC hR' h1 hc₀
      have hf₁ := HeapFrameCut.of_full hprot hW.extent_ge hfr
        (show GlobalFrame ext L resv V rd V₀ rd₀ from IncEach.heapFrame hX hres hrange hi)
      have hk₀ : ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
          ∃ o', V₀.heap c = some o' ∧ (rcKind o'.1.rc).logical = none := by
        rw [hi.1]; exact (KeepsBodies.incEach hrange _).2
      have hRs₀ : UntrackedResets V₀.heap Rs := hRs.mono hk₀
      have hR₀' := hR₀.of_resets hRs₀
      have hf₂ := CodeCall.frameCutFromX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
        (fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx) hprot hXo hf₁
      obtain ⟨-, -, R₂, K₂, -, -, -, hC₂, hU₂, hR₂, hW₂, -⟩ :=
        CodeCall.globalInv_eventsX hW₀ hsub hL hpost hG hB hC₀ hRs₀ hR₀'
          fun io hx => hK.at_call hl hW₀ hsub hG hB hC₀ hRs₀ hR₀' hpre io hx
      obtain ⟨X₂, hX₂⟩ := hW₂.laidOff
      have hf₂' : 0 < argRefs (g :: f :: args.drop k) f := argRefs_pos (by simp) hp
      exact HeapFrameCut.of_full hprot hW₂.extent_ge hf₂ ((hC₂.dropFrame (hR₂.resets hU₂) hB hX₂
        (fun b hb => (hW₂.reserved b hb).1) hf₂' hret).congr (count_stale_resets hU₂))

/-- **Application with ref exchanges over the global invariant**
(`ApplyAux.callGlobal_events` over `CodeSpecs.LegalLaidX`), from a state
over the ledger `L` with resets `Rs` at untracked counts and the premise
on `L`, every callee meeting the Kept device on `L`
(`CodeSpecs.SwapsKeepKept`): every return is over the ledger with the
codes' resets after `Rs`, the premise on `L` and the layout holding
there. -/
theorem ApplyAux.callGlobal_eventsX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hK : CodeSpecs.SwapsKeepKept (A := A) S B L D) :
    ∀ (fuel : Nat) {Rs : List InFlight} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext (L ++ Rs) D (CallState.entry (f :: args) V rd) K →
      UntrackedResets V.heap Rs →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      (r = f ∨ r < addrSpace) ∧
        ∃ R₂ K₂, UntrackedResets V'.heap (Rs ++ R₂) ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
          CallGlobal ext (L ++ (Rs ++ R₂)) D (CallState.entry [r] V' rd') (K ++ K₂) ∧
          CallReads R B L D (CallState.entry [r] V' rd') ∧
          (CallState.entry [r] V' rd').ReadsLaid A R resv ∧
          ∀ c o, V.heap c = some o → (rcKind o.1.rc).logical = none →
            ∃ o', V'.heap c = some o' ∧ (rcKind o'.1.rc).logical = none
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, Rs, f, r, args, V, V', rd, rd', K, hargs, hW, hC, hRs, hR, h => by
    have hR' := hR.resets hRs
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      obtain ⟨K₂, hC₂, hR₂, hW₂⟩ := DecEach.callGlobal hB hp hC hR' hW hd
      have hU : UntrackedResets V'.heap Rs := hRs.mono (DecEach.keepsBodies hd).2
      exact ⟨.inl rfl, [], K₂, by simpa using hU, fun _ => rfl, by simpa using hC₂,
        hR₂.of_resets hU, hW₂, (DecEach.keepsBodies hd).2⟩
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
      · obtain ⟨K₂, hC₂, hR₂, hW₂, hk₂⟩ := FixArgs.callGlobal_keeps hpk hG hB hW hp hC hR' h
        have hU : UntrackedResets V'.heap Rs := hRs.mono hk₂
        exact ⟨.inr (FixArgs.result_lt h), [], K₂, by simpa using hU, fun _ => rfl,
          by simpa using hC₂, hR₂.of_resets hU, hW₂, hk₂⟩
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        have hk₁ := (ReleaseClosure.keepsBodies hrel fun c o h => (hC.objs c o h).1).2
        obtain ⟨K₁, hC₁, hR₁, hW₁⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR' hrel
        have hRs₁ : UntrackedResets V₁.heap Rs := hRs.mono hk₁
        have hl : ∀ w ∈ fixed ++ args, w < addrSpace := fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hfix w hw
          · exact hargs w hw
        have hC₁' : CallGlobal ext (L ++ Rs) D (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁) (K ++ K₁) := by
          rw [List.append_nil]; exact hC₁
        have hR₁' : CallReads R B L D (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁) := by
          rw [List.append_nil]; exact hR₁.of_resets hRs₁
        have hW₁' : (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁).ReadsLaid A R resv := by
          rw [List.append_nil]; exact hW₁
        obtain ⟨hg, -, R₂, K₂, -, -, hz₂, hC₂, hU₂, hR₂, hW₂, hk₂⟩ :=
          CodeCall.globalInv_eventsX (l := fixed ++ args) (rest := [])
          hW₁' (hSG fn spec hs)
          (fun hl' hu hE => hS fn spec hs _ _ _ hl hl' hu hE hpre) hpost hG hB hC₁' hRs₁ hR₁'
          fun io hx => (hK fn spec hs _ _ _ _).at_call hl hW₁' (hSG fn spec hs) hG hB hC₁' hRs₁ hR₁' hpre io hx
        exact ⟨.inr hg, R₂, K₁ ++ K₂, hU₂, fun hops => hz₂ (hops fn spec hs),
          by simpa only [List.append_assoc] using hC₂, hR₂, hW₂, untracked_keep_trans hk₁ hk₂⟩
      · obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        obtain ⟨hg, R₁, K₁, hF₁, hz₁, hC₃, hR₃, hW₃, hk₁⟩ := OverCall.callGlobal_eventsX hG hB hW hp
          ho hC hRs hR (hSG fn spec hs) hcall (fun hl hu hE => hS fn spec hs _ _ _ (hfa _) hl hu hE hpre)
          hpost hret (hK fn spec hs _ _ _ _) (hfa _) hpre
        obtain ⟨hr, R₂, K₂, hF₂, hz₂, hC', hR'', hW', hk₂⟩ :=
          ApplyAux.callGlobal_eventsX hS hpk hSG hG hB hK fuel
            (fun w hw => hargs w (List.mem_of_mem_drop hw)) hW₃ hC₃ hF₁ hR₃ happ
        exact ⟨.inr (hr.elim (fun e => e ▸ hg) id), R₁ ++ R₂, K₁ ++ K₂,
          by simpa only [List.append_assoc] using hF₂,
          fun hops => by rw [hz₁ (hops fn spec hs), hz₂ hops]; rfl,
          by simpa only [List.append_assoc] using hC', hR'', hW', untracked_keep_trans hk₁ hk₂⟩

/-- **Application with ref exchanges keeps the caller's part**
(`ApplyAux.globalFrame_ledger` over `CodeSpecs.LegalLaidX`), every callee
meeting the Kept device and the frame device on `L`. -/
theorem ApplyAux.globalFrame_ledgerX {S : CodeSpecs} (hS : CodeSpecs.LegalLaidX E S)
    (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hK : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D) :
    ∀ (fuel : Nat) {Rs : List InFlight} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext (L ++ Rs) D (CallState.entry (f :: args) V rd) K →
      UntrackedResets V.heap Rs →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      GlobalFrame ext L resv V rd V' rd'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, Rs, f, r, args, V, V', rd, rd', K, hargs, hW, hC, hRs, hR, h => by
    have hR' := hR.resets hRs
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      obtain ⟨X, hX⟩ := hW.laidOff
      exact (DecEach.globalFrame hB hC hR' hX (fun b hb => (hW.reserved b hb).1)
        (fun c => by
          show argRefs args c ≤ argRefs (_ :: args) c
          rw [argRefs_cons_scalar hp]; exact Nat.le_refl _) hd).congr (count_stale_resets hRs)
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
      · exact (FixArgs.globalFrame hG hB hW hp hC hR' h).congr (count_stale_resets hRs)
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        have hf₁ := (ReleaseClosure.globalFrame hB hW hp hC hR' hrel).congr (count_stale_resets hRs)
        have hk₁ := (ReleaseClosure.keepsBodies hrel fun c o h => (hC.objs c o h).1).2
        obtain ⟨K₁, hC₁, hR₁, hW₁⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR' hrel
        have hRs₁ : UntrackedResets V₁.heap Rs := hRs.mono hk₁
        have hl : ∀ w ∈ fixed ++ args, w < addrSpace := fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hfix w hw
          · exact hargs w hw
        have hC₁' : CallGlobal ext (L ++ Rs) D (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁) (K ++ K₁) := by
          rw [List.append_nil]; exact hC₁
        have hR₁' : CallReads R B L D (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁) := by
          rw [List.append_nil]; exact hR₁.of_resets hRs₁
        have hW₁' : (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁).ReadsLaid A R resv := by
          rw [List.append_nil]; exact hW₁
        exact hf₁.trans (CodeCall.globalFrameX (l := fixed ++ args) (rest := [])
          hW₁' (hSG fn spec hs)
          (fun hl' hu hE => hS fn spec hs _ _ _ hl hl' hu hE hpre) hpost hG hB hC₁' hRs₁ hR₁'
          (fun io hx => (hK fn spec hs _ _ _ _).at_call hl hW₁' (hSG fn spec hs) hG hB hC₁' hRs₁ hR₁' hpre io hx)
          (fun io hx => (hKu fn spec hs _ _ _ _).at_call hl hW₁' (hSG fn spec hs) hG hB hC₁' hRs₁ hR₁' hpre io hx))
      · obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        have hL := fun hl hu hE => hS fn spec hs _ _ _ (hfa _) hl hu hE hpre
        have hf₁ := OverCall.globalFrameX hG hB hW hp ho hC hRs hR (hSG fn spec hs) hcall hL hpost
          hret (hK fn spec hs _ _ _ _) (hKu fn spec hs _ _ _ _) (hfa _) hpre
        obtain ⟨-, R₁, K₁, hF₁, -, hC₃, hR₃, hW₃, -⟩ := OverCall.callGlobal_eventsX hG hB hW hp ho
          hC hRs hR (hSG fn spec hs) hcall hL hpost hret (hK fn spec hs _ _ _ _) (hfa _) hpre
        exact hf₁.trans (ApplyAux.globalFrame_ledgerX hS hpk hSG hG hB hK hKu fuel
          (fun w hw => hargs w (List.mem_of_mem_drop hw)) hW₃ hC₃ hF₁ hR₃ happ)

/-- **Application with ref exchanges keeps a cut frame carried from an
earlier view** (`OverCall.frameCutFromX` at each over-application,
`CodeCall.frameCutFromX` at the saturated call, each of `apply.cpp`'s own
steps by its full frame), every callee meeting the Kept device on `L`. -/
theorem ApplyAux.frameCutFromX {S : CodeSpecs} {X P₀ : Nat → Prop} {Vo : AllocView}
    {rdo : ByteReader} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hK : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hprot : ∀ H, (∀ c, P₀ c → ¬ X c → SameShape Vo.heap H c) → ∀ c, P₀ c → GlobalProtected ext L H c)
    (hXo : ∀ x, P₀ x → IsRefAt Vo.heap x → X x) :
    ∀ (fuel : Nat) {Rs : List InFlight} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader} {K : List InFlight},
      (∀ w ∈ args, w < addrSpace) → (CallState.entry (f :: args) V rd).ReadsLaid A R resv →
      CallGlobal ext (L ++ Rs) D (CallState.entry (f :: args) V rd) K →
      UntrackedResets V.heap Rs →
      CallReads R B L D (CallState.entry (f :: args) V rd) →
      HeapFrameCut X P₀ resv Vo rdo V rd →
      ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      HeapFrameCut X P₀ resv Vo rdo V' rd'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, Rs, f, r, args, V, V', rd, rd', K, hargs, hW, hC, hRs, hR, hfr, h => by
    have hR' := hR.resets hRs
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      obtain ⟨X', hX⟩ := hW.laidOff
      exact HeapFrameCut.of_full hprot hW.extent_ge hfr
        ((DecEach.globalFrame hB hC hR' hX (fun b hb => (hW.reserved b hb).1)
          (fun c => by
            show argRefs args c ≤ argRefs (_ :: args) c
            rw [argRefs_cons_scalar hp]; exact Nat.le_refl _) hd).congr (count_stale_resets hRs))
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
      · exact HeapFrameCut.of_full hprot hW.extent_ge hfr
          ((FixArgs.globalFrame hG hB hW hp hC hR' h).congr (count_stale_resets hRs))
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        have hf₁ := HeapFrameCut.of_full hprot hW.extent_ge hfr
          ((ReleaseClosure.globalFrame hB hW hp hC hR' hrel).congr (count_stale_resets hRs))
        have hk₁ := (ReleaseClosure.keepsBodies hrel fun c o h => (hC.objs c o h).1).2
        obtain ⟨K₁, hC₁, hR₁, hW₁⟩ := ReleaseClosure.callGlobal hG hB hW hp ho hC hR' hrel
        have hRs₁ : UntrackedResets V₁.heap Rs := hRs.mono hk₁
        have hl : ∀ w ∈ fixed ++ args, w < addrSpace := fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hfix w hw
          · exact hargs w hw
        have hC₁' : CallGlobal ext (L ++ Rs) D (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁) (K ++ K₁) := by
          rw [List.append_nil]; exact hC₁
        have hR₁' : CallReads R B L D (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁) := by
          rw [List.append_nil]; exact hR₁.of_resets hRs₁
        have hW₁' : (CallState.entry ((fixed ++ args) ++ []) V₁ rd₁).ReadsLaid A R resv := by
          rw [List.append_nil]; exact hW₁
        exact CodeCall.frameCutFromX (l := fixed ++ args) (rest := [])
          hW₁' (hSG fn spec hs)
          (fun hl' hu hE => hS fn spec hs _ _ _ hl hl' hu hE hpre) hpost hG hB hC₁' hRs₁ hR₁'
          (fun io hx => (hK fn spec hs _ _ _ _).at_call hl hW₁' (hSG fn spec hs) hG hB hC₁' hRs₁ hR₁' hpre io hx) hprot hXo hf₁
      · obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        have hL := fun hl hu hE => hS fn spec hs _ _ _ (hfa _) hl hu hE hpre
        have hf₁ := OverCall.frameCutFromX hG hB hW hp ho hC hRs hR (hSG fn spec hs) hcall hL hpost
          hret (hK fn spec hs _ _ _ _) (hfa _) hpre hprot hXo hfr
        obtain ⟨-, R₁, K₁, hF₁, -, hC₃, hR₃, hW₃, -⟩ := OverCall.callGlobal_eventsX hG hB hW hp ho
          hC hRs hR (hSG fn spec hs) hcall hL hpost hret (hK fn spec hs _ _ _ _) (hfa _) hpre
        exact ApplyAux.frameCutFromX hS hpk hSG hG hB hK hprot hXo fuel
          (fun w hw => hargs w (List.mem_of_mem_drop hw)) hW₃ hC₃ hF₁ hR₃ hf₁ happ

/-- **`Apply` with ref exchanges over the global invariant**
(`Apply.globalInv_events` over `CodeSpecs.LegalLaidX`), every callee
meeting the Kept device (`CodeSpecs.SwapsKeepKept`). -/
theorem Apply.globalInv_eventsX {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) :
    ∃ R₂ K₂, UntrackedResets V'.heap R₂ ∧ (CodeSpecs.OpsOnly S → R₂ = []) ∧
      UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (R₂ ++ (K ++ K₂))) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      CallReads R B (L ++ R₂) D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨-, R₂, K₂, hF, hz, hC, hR', hW', -⟩ := ApplyAux.callGlobal_eventsX hS hpk hSG hG hB hsw _
    (Rs := []) hargs hW (by simpa using CallGlobal.entry_laid hW h hK hrange)
    (UntrackedResets.nil _) hR hap.2
  simp only [List.nil_append] at hF hC
  refine ⟨R₂, K₂, hF, hz, hC.skips, ?_, fun c o h => (hC.objs c o h).1, hR', hR'.resets hF, hW'⟩
  have := hC.inv.congr_held (held' := fun q => ext q + resultRefs r q) fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton]
  rwa [List.append_assoc] at this

/-- **`Apply` with ref exchanges over the global invariant**, the
codes' resets in skips' place (`Apply.globalInv` over
`CodeSpecs.LegalLaidX`, `CallGlobal.pad_resets`). -/
theorem Apply.globalInvX {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) :
    ∃ K₂, UntrackedSkips V'.heap (K ++ K₂) ∧
      GlobalInv V' (fun q => ext q + resultRefs r q) (L ++ (K ++ K₂)) D ∧
      (∀ c o, V'.heap c = some o → RcRange o.1.rc) ∧
      CallReads R B L D (CallState.entry [r] V' rd') ∧
      (CallState.entry [r] V' rd').ReadsLaid A R resv := by
  obtain ⟨-, R₂, K₂, hF, -, hC, hR', hW', -⟩ := ApplyAux.callGlobal_eventsX hS hpk hSG hG hB hsw _
    (Rs := []) hargs hW (by simpa using CallGlobal.entry_laid hW h hK hrange)
    (UntrackedResets.nil _) hR hap.2
  simp only [List.nil_append] at hF hC
  obtain ⟨K', -, hC'⟩ := hC.pad_resets hF
  rw [List.append_assoc] at hC'
  exact ⟨K₂ ++ K', hC'.skips, hC'.inv.congr_held fun q => by
    show ext q + argRefs [r] q = _; rw [argRefs_singleton], fun c o h => (hC'.objs c o h).1, hR', hW'⟩

/-- **`Apply` with ref exchanges keeps the caller's part**
(`Apply.globalFrame` over `CodeSpecs.LegalLaidX`), every callee meeting
the Kept device and the frame device on `L`. -/
theorem Apply.globalFrameX {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D) (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) : GlobalFrame ext L resv V rd V' rd' :=
  ApplyAux.globalFrame_ledgerX hS hpk hSG hG hB hsw hKu _ (Rs := []) hargs hW
    (by simpa using CallGlobal.entry_laid hW h hK hrange) (UntrackedResets.nil _) hR hap.2

/-- **`Apply` with ref exchanges keeps the caller's part reached without
passing a ref** (`GlobalFrameCut` with the cut `IsRefAt V.heap`, the refs
at the application's entry), every callee meeting the Kept device on
`L`, with no premise on the exchanged refs (`ApplyAux.frameCutFromX`):
a ref a callee exchanges that the cut part reaches was a ref at the
entry, the cut part's other objects having kept their shapes. Without
the Kept device the conclusion fails: an exchange cutting a kept
target's only kept path lets a later drop delete it, a root of the cut
part (`RefSTApply2.lean`). -/
theorem Apply.globalFrame_cut {S : CodeSpecs} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hap : Apply S E f args V rd (.ok (r, V', rd'))) :
    GlobalFrameCut (IsRefAt V.heap) ext L resv V rd V' rd' :=
  ApplyAux.frameCutFromX (X := IsRefAt V.heap) (P₀ := GlobalProtectedCut (IsRefAt V.heap) ext L V.heap)
    (Vo := V) (rdo := rd) hS hpk hSG hG hB hsw
    (fun _ hsh _ hc => GlobalProtectedCut.protected_of_shape (fun _ h => h) (fun _ _ => rfl) hsh hc)
    (fun _ _ h => h) _ (Rs := []) hargs hW
    (by simpa using CallGlobal.entry_laid hW h hK hrange) (UntrackedResets.nil _) hR
    (HeapFrameCut.refl _ _ _ _ _) hap.2

/-! ### Forcing a thunk with ref exchanges -/

/-- **Forcing a thunk keeps a cut frame off the thunk, given the
application's, the clearing in hand** (`ThunkForce.heapFrameCut_of` with
the clearing's facts passed to `happ`): the closure slot nonzero, the
write clearing it and the cleared word, which the application's context
at the cleared view needs (`ThunkForce.cleared`). -/
theorem ThunkForce.heapFrameCut_ofX {S : CodeSpecs} {X : Nat → Prop} {t r : Nat}
    {V V' : AllocView} {rd rd' : ByteReader}
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (happ : ∀ hdr size c rd₁ V₂ rd₂, V.heap t = some (hdr, .sealed .thunk size [0, c]) →
      c ≠ 0 → WritesOnly rd rd₁ (t + 16) 8 → WordAt rd₁ (t + 16) 0 →
      Apply1 S E c (box 0) (V.setThunk t hdr size 0 0) rd₁ (.ok (r, V₂, rd₂)) →
      HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd
        (V.setThunk t hdr size 0 0) rd₁ →
      HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd V₂ rd₂ ∧
        (∃ X₂, V₂.LaidOff A X₂ rd₂) ∧ ∀ b ∈ resv, b ∈ V₂.pending)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd V' rd' := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ₁, ht2, rfl, hw2, -⟩ := h
  have htR : (CallState.entry [] V rd).Reads R t := .root (.inr hRt)
  have hsz : size = 24 := (hW.objAt htR ht).2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨X₀, hX₀⟩ := hW.laidOff
  have hres : ∀ b ∈ resv, b ∈ V.pending := fun b hb => (hW.reserved b hb).1
  have hnt : ¬ GlobalProtectedOffCut X t ext L V.heap t := fun h => h.ne rfl
  have hf₁ : HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd
      (V.setThunk t hdr size 0 0) rd₁ :=
    (HeapFrame.setThunk hX₀ hres hnt ht (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw1).cut (fun _ h => h) fun c o ho => (hX₀.1.ok ho).2
  obtain ⟨hf₂, ⟨X₂, hX₂⟩, hres₂⟩ := happ hdr size c rd₁ V₂ rd₂ ht hc0 hw1 hz1 happ₁ hf₁
  have hf₃ : HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V₂ rd₂
      (V₂.setThunk t hdr₂ size r 0) rd' :=
    (HeapFrame.setThunk hX₂ hres₂ hnt ht2 (Nat.le_add_right _ _)
      (by simp only [Obj.extent]; omega) hw2).cut (fun _ h => h) fun c o ho => (hX₂.1.ok ho).2
  exact hf₂.trans hf₃

/-- **Forcing a thunk with ref exchanges keeps a cut frame off the
thunk** (`ThunkForce.heapFrameCut_ofX` instantiated): at the cleared
view the application's context holds (`ThunkForce.cleared`, from the
clearing's facts), so the application, every callee meeting the Kept
device on `L`, keeps the cut frame to its result
(`ApplyAux.frameCutFromX`, the slice kept at every heap keeping its
shapes off the cut) and lays its result view out with the reserved
blocks pending (`ApplyAux.callGlobal_eventsX`). -/
theorem ThunkForce.heapFrameCutX {S : CodeSpecs} {X : Nat → Prop} {t r : Nat}
    {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q) (hK : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hXo : ∀ x, GlobalProtectedOffCut X t ext L V.heap x → IsRefAt V.heap x → X x)
    (hW : (CallState.entry [] V rd).ReadsLaid A R resv) (hRt : R t)
    (hC : CallGlobal ext L D (CallState.entry [] V rd) K)
    (hR : CallReads R B L D (CallState.entry [] V rd)) (hoff : ThunkKeptOff B L D t V)
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    HeapFrameCut X (GlobalProtectedOffCut X t ext L V.heap) resv V rd V' rd' := by
  have hprot : ∀ H, (∀ c, GlobalProtectedOffCut X t ext L V.heap c → ¬ X c →
      SameShape V.heap H c) → ∀ c, GlobalProtectedOffCut X t ext L V.heap c →
      GlobalProtected ext L H c := fun H hsh c hc =>
    (GlobalProtectedOffCut.protectedCut_of (H := H) (fun _ _ => rfl)
      ((GlobalProtectedOffCut.of_shape hsh).mpr hc)).globalProtected
  have hargs : ∀ w ∈ [box 0], w < addrSpace := fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega
  refine ThunkForce.heapFrameCut_ofX hW hRt
    (fun hdr size c rd₁ V₂ rd₂ ht hc0 hw1 hz1 happ hf₁ => ?_) h
  obtain ⟨hC₁, hR₁, hW₁⟩ := ThunkForce.cleared hG hW hRt hC hR ht hc0 (hoff _ _ _ ht) hw1 hz1
  have hC₁' : CallGlobal ext (L ++ []) D
      (CallState.entry [c, box 0] (V.setThunk t hdr size 0 0) rd₁) K := by
    rw [List.append_nil]; exact hC₁
  obtain ⟨-, -, -, -, -, -, -, hW₂, -⟩ := ApplyAux.callGlobal_eventsX hS hpk hSG hG hB hK _
    (Rs := []) hargs hW₁ hC₁' (UntrackedResets.nil _) hR₁ happ.2
  exact ⟨ApplyAux.frameCutFromX (Vo := V) (rdo := rd) hS hpk hSG hG hB hK hprot hXo _
      (Rs := []) hargs hW₁ hC₁' (UntrackedResets.nil _) hR₁ hf₁ happ.2,
    hW₂.laidOff, fun b hb => (hW₂.reserved b hb).1⟩

end ArmsX

/-! ## Representations kept -/

/-- **A representation the caller holds survives an application with
ref exchanges** (`Apply.keeps_repr_global` over `CodeSpecs.LegalLaidX`),
every callee meeting the Kept device and the frame device on `L`, the
footprint protected as in the merged form. -/
theorem Apply.keeps_repr_globalX {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {f r w : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D) (hKu : CodeSpecs.SwapsUnprotectedLaid (A := A) S B L D)
    (hap : Apply S E f args V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a → GlobalProtected ext L V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrame.keeps_repr (Apply.globalFrameX hS hpk hSG hG hB hargs hW h hK hrange hR hsw hKu hap)
    hfp hx

/-- **A representation the caller holds survives an application with
ref exchanges, no premise on the exchanged refs** (`Apply.globalFrame_cut`),
when its footprint lies in the caller's part reached without passing a
ref of the entry heap, off those refs, every callee meeting the Kept
device on `L`. `¬ IsRefAt` on the footprint is a sufficient condition
that does not inspect the codes' executions, not an exact one: a more
precise condition over the whole footprint, admitting the refs in it
that no code exchanges, would see more (`RefSTApply2.lean`); a ref
merely not exchanged at the footprint's root is not enough, as a ref it
reaches may be. -/
theorem Apply.keeps_repr_global_cut {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {f r w : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hsw : CodeSpecs.SwapsKeepKept (A := A) S B L D)
    (hap : Apply S E f args V rd (.ok (r, V', rd')))
    (hfp : ∀ a, Footprint V.heap w a →
      GlobalProtectedCut (IsRefAt V.heap) ext L V.heap a ∧ ¬ IsRefAt V.heap a)
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w :=
  HeapFrameCut.keeps_repr (Apply.globalFrame_cut hS hpk hSG hG hB hargs hW h hK hrange hR hsw hap)
    hfp hx

/-- **A representation the caller holds survives an application of a
table legal with exchanges admitted**, by either route: the cut one
(`Apply.keeps_repr_global_cut`: the Kept device, the footprint in the cut
part off the entry's refs) or the exchange-free one (the table legal at
the layout, `CodeSpecs.LegalLaid`, its codes exchanging nothing, with the
merged form's protected footprint, `Apply.keeps_repr_global`). Neither
disjunct is exact: `¬ IsRefAt` on the footprint does not inspect the
codes' executions, and `CodeSpecs.OpsOnly` is one sufficient condition
for the second (`CodeSpecs.LegalLaidX.legalLaid_of_opsOnly`). The
application layer only; the thunk forms are REFST-APPLY-2b's. -/
theorem Apply.keeps_repr_global_or {α : Type} [LeanRepr α] [LeanRepr.Local α] {E : RuntimeEnv A}
    {R : Nat → Prop} {B : Nat → Nat} {ext : Nat → Nat} {L K : List InFlight} {D : List Nat}
    {resv : List (Nat × Nat)} {S : CodeSpecs} {f r w : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} {x : α} (hS : CodeSpecs.LegalLaidX E S) (hpk : E.Packable)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → R q) (hG : ∀ g, R g → 0 < ext g)
    (hB : ∀ q, B q ≤ ext q)
    (hargs : ∀ w ∈ args, w < addrSpace)
    (hW : (CallState.entry (f :: args) V rd).ReadsLaid A R resv)
    (h : GlobalInv V (fun q => ext q + argRefs (f :: args) q) (L ++ K) D)
    (hK : UntrackedSkips V.heap K) (hrange : ∀ c o, V.heap c = some o → RcRange o.1.rc)
    (hR : CallReads R B L D (CallState.entry (f :: args) V rd))
    (hap : Apply S E f args V rd (.ok (r, V', rd')))
    (hor : (CodeSpecs.SwapsKeepKept (A := A) S B L D ∧ ∀ a, Footprint V.heap w a →
        GlobalProtectedCut (IsRefAt V.heap) ext L V.heap a ∧ ¬ IsRefAt V.heap a) ∨
      (CodeSpecs.LegalLaid E S ∧ ∀ a, Footprint V.heap w a → GlobalProtected ext L V.heap a))
    (hx : LeanRepr.boxed V.heap x w) : LeanRepr.boxed V'.heap x w := by
  rcases hor with ⟨hsw, hfp⟩ | ⟨hL, hfp⟩
  · exact Apply.keeps_repr_global_cut hS hpk hSG hG hB hargs hW h hK hrange hR hsw hap hfp hx
  · exact Apply.keeps_repr_global hL hpk hSG hG hB hargs hW h hK hrange hR hap hfp hx

end LeanObjectModel
