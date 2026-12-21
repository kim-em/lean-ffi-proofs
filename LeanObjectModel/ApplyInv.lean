/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ClosureArity
public import LeanObjectModel.Force

/-!
# Application keeps the call invariant

`lean_apply_*` (`Apply`) runs code: the callee's spec, once its closure
is released. The contract accepts any return of that spec (`spec.Post`),
so what holds after it is what the spec's executions keep. Under the
operation rules (`CodeSpec.Legal`, at the adapter's environment `E`),
every return of a legal callee keeps the call invariant (`CallInv`, so
`AllocView.WF A` among it): `CallPost.summary`. Here that is carried
through every arm of `apply.cpp`: an erased function (`DecEach`), an
under-application (`fix_args`, a fresh closure published from the
call's tokens), a saturated call (the release, then the code), and an
over-application (the closure retired, released or kept by the frame
through the call, the result applied to the rest), at every depth.

The premise on the callees is `CodeSpecs.Legal E S`: each spec in `S` is
legal under `E` at every entry state in its domain. The premise on the
environment is that it grants packable blocks (`Packable`, the
runtime's worklist bound, which a published object's address needs;
implied in any profile with `top ≤ 2 ^ 48`, `RuntimeEnv.packable_of_le`).

So `Apply`, and the thunk forcing that runs code through it
(`ThunkForce`, `ThunkGetAny`, `ThunkGetOwn`), keep `AllocView.WF A`
(`Apply.wf`, `ThunkForce.wf`).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- Every code spec of `S` is legal under the environment `E` at every
entry state in its domain: from any frame, a state satisfying the entry
conditions (`EntryOK`) at which the spec's precondition holds. This is
what a closure's code obeys (the closure-argument premise, PLAN.md), at
the environment the adapter's allocator refines. -/
def CodeSpecs.Legal (E : RuntimeEnv A) (S : CodeSpecs) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ (F : CallFrame) args V rd,
    EntryOK A F spec.globals args V rd → spec.Pre args V rd → spec.Legal E args V rd

/-- An environment whose grants are packable: every block it hands out
has a base the runtime's worklist can link (`Packable`). -/
def RuntimeEnv.Packable (E : RuntimeEnv A) : Prop :=
  ∀ p n, 0 < n → E.Fresh p n → LeanObjectModel.Packable p

/-- In a profile no wider than `2 ^ 48`, every environment's grants are
packable. -/
theorem RuntimeEnv.packable_of_le (E : RuntimeEnv A) (hA : A.top ≤ 2 ^ 48) : E.Packable :=
  fun p n hn h => AddrProfile.packable_of_le hA hn (E.fresh_ok p n h)

/-- A closure's references are the tokens of its fixed arguments. -/
theorem closure_refs_argRefs (fn ar : Nat) (l : List Nat) (q : Nat) :
    (ObjBody.closure fn ar l).refs.count q = argRefs l q := by
  simp only [argRefs, ObjBody.refs, ObjBody.fields]
  by_cases hq : IsScalar q
  · simp only [hq, ite_true]
    exact List.count_eq_zero.mpr fun hm => by simp [List.mem_filter, hq] at hm
  · rw [List.count_filter (by simp [hq])]; simp [hq]

/-! ## A call to code from a state holding more tokens -/

/-- A call to a legal spec on `l` from an entry state on `l ++ rest`
returns to an entry state on the result and `rest`: the tokens of
`rest` stay with the frame through the call (`CallInv.frame_out`) and
come back after it (`CallInv.frame_in`), what they reach kept in a
drop's storage (`CallPost.keeps_dropStorage_of`). -/
theorem EntryOK.call {E : RuntimeEnv A} {F : CallFrame} {spec : CodeSpec} {l rest : List Nat}
    {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hI : EntryOK A F (fun _ => False) (l ++ rest) V₀ rd₀)
    (hL : ∀ F', EntryOK A F' spec.globals l V₀ rd₀ → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂))) :
    EntryOK A F (fun _ => False) (g :: rest) V₂ rd₂ ∧ g < addrSpace := by
  have hI' : CallInv A F (fun _ => False) ⟨V₀, rd₀, fun q => argRefs l q + argRefs rest q, [], []⟩ :=
    CallInv.of_held (fun q => argRefs_append l rest q) hI
  have hE : EntryOK A ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ spec.globals l V₀ rd₀ :=
    hI'.frame_out
  obtain ⟨obs, hx⟩ := hpost
  have hcp := (hL _ hE obs _ hx).1
  have hS : DropStorage V₀ (0 < argRefs rest ·) := fun c hc =>
    hI.storage c (hc.mono_roots fun q (hq : 0 < argRefs rest q) => .inl (by
      show 0 < argRefs (l ++ rest) q; rw [argRefs_append]; omega))
  have hS₂ := CallPost.keeps_dropStorage_of (R := (0 < argRefs rest ·))
    (fun q (hq : 0 < argRefs rest q) => by dsimp only; omega) hE hcp hS
  have hE₂ := CallPost.entryOK_result hE hcp
  have h := CallInv.frame_in (e := argRefs rest) (G := fun _ => False) hE₂ (fun _ h => h.elim) hS₂
  exact ⟨CallInv.of_held (fun q => (argRefs_append [g] rest q).symm) h, hcp.1⟩

/-! ## The erased arm -/

/-- `lean_dec` of each word in turn spends their tokens. -/
theorem DecEach.inv {F : CallFrame} {G : Nat → Prop} :
    ∀ {ws : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {h : Nat → Nat},
      CallInv A F G ⟨V, rd, fun q => h q + argRefs ws q, [], []⟩ → DecEach ws V rd V' rd' →
      CallInv A F G ⟨V', rd', h, [], []⟩
  | [], _, _, _, _, _, hI, hd => by
    obtain ⟨rfl, rfl⟩ := hd
    exact CallInv.of_held (fun q => by simp [argRefs]) hI
  | w :: ws, V, V', rd, rd', h, hI, hd => by
    unfold DecEach at hd
    split at hd
    · rename_i hw
      refine DecEach.inv (CallInv.of_held (fun q => ?_) hI) hd
      simp only [argRefs, List.count_cons]
      split
      · rfl
      · have : q ≠ w := fun e => by subst e; contradiction
        simp [Ne.symm this]
    · rename_i hw
      obtain ⟨V₁, rd₁, hdr, hrest⟩ := hd
      have hh : 0 < h w + argRefs (w :: ws) w := by
        have := argRefs_pos (l := w :: ws) List.mem_cons_self hw; omega
      have hI₁ := (CallStep.inv_drop (s := ⟨V, rd, fun q => h q + argRefs (w :: ws) q, [], []⟩)
        hI hh hdr).1
      refine DecEach.inv (CallInv.of_held (fun q => ?_) hI₁) hrest
      simp only [argRefs, List.count_cons]
      by_cases hq : IsScalar q
      · have : q ≠ w := fun e => hw (e ▸ hq)
        simp [hq, this]
      · by_cases hqw : q = w
        · subst hqw; simp [hq]
        · simp [hq, hqw, Ne.symm hqw]

/-! ## The under-application arm -/

/-- `fix_args` keeps the invariant: from an entry state on the closure
and the arguments, the fresh closure is a raw block the call fills and
publishes from the arguments' tokens and the old closure's (moved by its
free, or taken by the increments of its release), and the old closure's
release spends the reference to it. The result is an entry state on the
new closure. -/
theorem FixArgs.entryOK {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hpk : E.Packable)
    (hI : EntryOK A F G (f :: args) V rd) (hp : ¬ IsScalar f)
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  obtain ⟨hdr, fn, ar, fixed, ho, hfresh, rd₁, hw, hobj, hrel⟩ := h
  have hfresh₀ := hfresh
  obtain ⟨hn0, hE, hrok, hH, hP, hB⟩ := hfresh
  have hrefs_o : ∀ q, (fixArgsObj fn ar (fixed ++ args)).2.refs.count q = argRefs (fixed ++ args) q :=
    fun q => closure_refs_argRefs fn ar (fixed ++ args) q
  have hrc : (fixArgsObj fn ar (fixed ++ args)).1.rc = 1 := rfl
  generalize fixArgsObj fn ar (fixed ++ args) = o at *
  have hrnone : V.heap r = none := by
    cases hc : V.heap r with
    | none => rfl
    | some o' =>
      have := hH r o' hc
      have := Obj.extent_ge (hI.wf.1.objAt hc).2.1
      omega
  have hrf : r ≠ f := fun e => by rw [e, ho] at hrnone; cases hrnone
  have hrs : ¬ IsScalar r := fun h => by
    have := hrok.2.1; unfold IsScalar at h; omega
  have hhf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
  -- the allocation: a raw block at `r`, its bytes those of the new closure
  have halloc : V.Allocated E rd o.extent r { V with pending := (r, o.extent) :: V.pending } rd₁ :=
    ⟨hn0, hE, hrok, ⟨hH, hP, hB⟩, rfl, hw⟩
  have hIa := (CallStep.inv_alloc (s := CallState.entry (f :: args) V rd) hI (hpk r _ hn0 hE) halloc).1
  let Va : AllocView := { V with pending := (r, o.extent) :: V.pending }
  have hVa : Va = { V with pending := (r, o.extent) :: V.pending } := rfl
  have hfa : Va.heap f = some (hdr, .closure fn ar fixed) := ho
  have hrel_eq := argRefs_release (fn := fn) (ar := ar) (fixed := fixed) hp args
  have hset_f : (V.addObj r o).heap f = some (hdr, .closure fn ar fixed) := by
    simp [AllocView.addObj, LeanHeap.set, Ne.symm hrf, ho]
  obtain ⟨hdr', fn', ar', fixed', ho', hrel⟩ := hrel
  rw [hset_f] at ho'
  simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.closure.injEq] at ho'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ho'
  split at hrel
  · -- exclusive: the old closure is freed first, then the new one published
    rename_i h1
    obtain ⟨o', m, hof, hfm, rfl, hwf⟩ := hrel
    have hfm' : (f, m) ∈ V.blocks := by
      simp only [AllocView.addObj, List.mem_cons, Prod.mk.injEq] at hfm
      rcases hfm with ⟨e, -⟩ | h
      · exact absurd e.symm hrf
      · exact h
    have hfree : FreeObject f Va rd₁ (.ok (Va.freeObj f, rd')) :=
      ⟨_, m, hfa, hfm', rfl, hwf⟩
    have hIb := (CallStep.inv_free (s := ⟨Va, rd₁, argRefs (f :: args), [(r, o.extent)], []⟩)
      hIa hhf hfa h1 hfree).1
    have hobj' : ObjAt A rd' r o := hobj.frame fun x h1 h2 => by
      refine hwf x ?_
      rcases hB _ hfm' with h | h
      · exact .inl (by simp only at h; omega)
      · exact .inr (by simp only at h; omega)
    have hIc := (CallStep.inv_publish (s := ⟨Va.freeObj f, rd',
      fun q => argRefs (f :: args) q - (if q = f then 1 else 0) + (ObjBody.closure fn ar fixed).refs.count q,
      [(r, o.extent)], []⟩) hIb List.mem_cons_self hobj' hrc (fun q => by
        dsimp only; rw [hrefs_o, hrel_eq q]; exact Nat.le_refl _)).1
    have hV : (Va.freeObj f).publish r o = (V.addObj r o).freeObj f := by
      simp only [AllocView.publish, AllocView.freeObj, AllocView.addObj, hVa, List.erase_cons_head,
        List.filter_cons, ne_eq, decide_not, hrf]
      congr 1
      · funext a
        simp only [LeanHeap.erase, LeanHeap.set]
        by_cases har : a = r
        · subst har; simp [hrf]
        · simp [har]
    rw [hV] at hIc
    simp only [List.erase_cons_head] at hIc
    refine CallInv.of_held (fun q => ?_) hIc
    rw [hrefs_o, hrel_eq q]
    simp only [argRefs, List.count_singleton]
    by_cases hq : IsScalar q
    · have : q ≠ r := fun e => hrs (e ▸ hq)
      simp [this, hq]
    · by_cases hqr : q = r
      · subst hqr; simp [hq]
      · simp [hq, hqr, Ne.symm hqr]
  · -- shared: the captures are incremented, the new closure published, the old one dropped
    rename_i h1
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrel
    have hwr : (ObjBody.closure fn ar fixed).refs.count r = 0 := List.count_eq_zero.mpr fun hm => by
      have := hI.wf.1.2.1 f _ ho r hm
      simp [CallState.entry, LeanHeap.Live, hrnone] at this
    obtain ⟨rfl, hbytes, hat⟩ := hinc
    let Va₂ : AllocView := { Va with heap := fun c => (Va.heap c).map fun o =>
      ({ o.1 with rc := incIter o.1.rc ((ObjBody.closure fn ar fixed).refs.count c) }, o.2) }
    have hinc' : IncEach (ObjBody.closure fn ar fixed).refs Va rd₁ Va₂ rd₂ := by
      refine ⟨rfl, fun x hx => hbytes x fun c oc hc hne => ?_, fun c oc hc hne => hat c oc ?_ hne⟩
      · simp only [AllocView.addObj, LeanHeap.set] at hc
        split at hc
        · subst_vars; rw [hwr] at hne; exact absurd rfl hne
        · exact hx c oc hc hne
      · have hcr : c ≠ r := fun e => by subst e; simp [hVa, hrnone] at hc
        simp [AllocView.addObj, LeanHeap.set, hcr]; exact hc
    have hIb := CallInv.incEach (ws := (ObjBody.closure fn ar fixed).refs) hIa (fun c hc =>
      ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) hfa hc⟩) hinc'
    have hobj' : ObjAt A rd₂ r o := hobj.frame fun x hx1 hx2 => by
      refine hbytes x fun c oc hc hne => ?_
      simp only [AllocView.addObj, LeanHeap.set] at hc
      split at hc
      · subst_vars; rw [hwr] at hne; exact absurd rfl hne
      · have h8 := Obj.extent_ge (hI.wf.1.objAt hc).2.1
        rcases hH c oc hc with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
    have hIc := (CallStep.inv_publish (s := ⟨Va₂, rd₂, fun q => argRefs (f :: args) q + (ObjBody.closure fn ar fixed).refs.count q,
      [(r, o.extent)], []⟩) hIb List.mem_cons_self hobj' hrc (fun q => by
        dsimp only; rw [hrefs_o, ← hrel_eq q]; omega)).1
    let bump : Nat → Obj → Obj := fun c o =>
      ({ o.1 with rc := incIter o.1.rc ((ObjBody.closure fn ar fixed).refs.count c) }, o.2)
    have hV : Va₂.publish r o = { V.addObj r o with heap := fun c => ((V.addObj r o).heap c).map (bump c) } := by
      simp only [AllocView.publish, AllocView.addObj, Va₂, hVa, bump, List.erase_cons_head]
      congr 1
      funext a
      simp only [LeanHeap.set]
      by_cases har : a = r
      · subst har; simp [hwr, incIter]
      · simp [har]
    rw [hV] at hIc
    simp only [List.erase_cons_head] at hIc
    have hh₂ : 0 < argRefs (f :: args) f + (ObjBody.closure fn ar fixed).refs.count f - o.2.refs.count f + (if f = r then 1 else 0) := by
      rw [hrefs_o, ← hrel_eq f]; simp only [ite_true]; omega
    have hId := (CallStep.inv_drop (s := ⟨_, rd₂, fun q => argRefs (f :: args) q + (ObjBody.closure fn ar fixed).refs.count q -
      o.2.refs.count q + (if q = r then 1 else 0), [], []⟩) hIc hh₂ hdec).1
    refine CallInv.of_held (fun q => ?_) hId
    dsimp only
    rw [hrefs_o, ← hrel_eq q]
    simp only [argRefs, List.count_singleton]
    have hle : (if q = f then 1 else 0) ≤ argRefs (f :: args) q := by
      split
      · subst_vars; exact hhf
      · exact Nat.zero_le _
    simp only [argRefs] at hle
    by_cases hq : IsScalar q
    · have h1 : q ≠ r := fun e => hrs (e ▸ hq)
      have h2 : q ≠ f := fun e => hp (e ▸ hq)
      simp [h1, h2, hq]
    · by_cases hqr : q = r
      · subst hqr; simp [hq, hrf]
      · simp [hq, hqr, Ne.symm hqr]; omega

/-- `fix_args`'s result is the address of a fresh block, below the
profile's `top`. -/
theorem FixArgs.result_lt {E : RuntimeEnv A} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (h : FixArgs E f args V rd (.ok (r, V', rd'))) : r < addrSpace := by
  obtain ⟨_, _, _, _, _, hfr, _⟩ := h
  have h1 := ObjAddrOK.le_addrSpace hfr.2.2.1
  have h2 := hfr.1
  omega

/-! ## Every arm -/

/-- **Application keeps the invariant**: an application's every return,
through each arm of `apply.cpp` and at every depth of over-application,
from an entry state on the closure and the arguments, is an entry state
on the result, when every callee is legal under `E` (`CodeSpecs.Legal`)
and `E` grants packable blocks. -/
theorem ApplyAux.entryOK {S : CodeSpecs} {E : RuntimeEnv A} (hS : CodeSpecs.Legal E S)
    (hpk : E.Packable) :
    ∀ (fuel : Nat) {F : CallFrame} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader},
      EntryOK A F (fun _ => False) (f :: args) V rd → ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      EntryOK A F (fun _ => False) [r] V' rd' ∧ (r = f ∨ r < addrSpace)
  | 0, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, F, f, r, args, V, V', rd, rd', hI, h => by
    by_cases hp : IsScalar f
    · simp only [ApplyAux, hp, ite_true] at h
      obtain ⟨rfl, hd⟩ := h
      refine ⟨DecEach.inv (h := argRefs [r]) (CallInv.of_held (fun q => ?_) hI) hd, .inl rfl⟩
      simp only [argRefs, List.count_cons, List.count_nil]
      split
      · rfl
      · have : q ≠ r := fun e => by subst e; contradiction
        simp [Ne.symm this]
    · simp only [ApplyAux, hp, ite_false] at h
      obtain ⟨hdr, fn, ar, fixed, ho, h⟩ := h
      split at h
      · exact ⟨FixArgs.entryOK hpk hI hp h, .inr (FixArgs.result_lt h)⟩
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        obtain ⟨hE₁, -⟩ := ReleaseClosure.entryOK hI hp ho hrel
        have := EntryOK.call (rest := []) (by simpa using hE₁)
          (fun F' hE => hS fn spec hs F' _ _ _ hE hpre) (by simpa using hpost)
        exact ⟨by simpa using this.1, .inr this.2⟩
      · rename_i rf _
        obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        have hsplit : fixed ++ args = (fixed ++ args.take (ar - fixed.length)) ++ args.drop (ar - fixed.length) := by
          rw [List.append_assoc, List.take_append_drop]
        have hL : ∀ F', EntryOK A F' spec.globals (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ →
            spec.Legal E (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ := fun F' hE => hS fn spec hs F' _ _ _ hE hpre
        have hhf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
        suffices hE : EntryOK A F (fun _ => False) (g :: args.drop (ar - fixed.length)) V₃ rd₃ ∧ g < addrSpace by
          have ih := ApplyAux.entryOK hS hpk fuel hE.1 happ
          exact ⟨ih.1, .inr (ih.2.elim (fun e => e ▸ hE.2) id)⟩
        unfold OverCall at hcall
        unfold OverReturn at hret
        cases rf with
        | true =>
          simp only [ite_true] at hcall hret
          obtain ⟨rfl, rfl⟩ := hret
          obtain ⟨hE₀, -⟩ := ReleaseClosure.entryOK hI hp ho hcall
          exact EntryOK.call (hsplit ▸ hE₀) hL hpost
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hcall hret
          split at hcall
          · rename_i h1
            obtain ⟨hn, -, rfl, rfl⟩ := hcall
            simp only [h1, ↓reduceIte] at hret
            obtain ⟨hI₀, hnot⟩ := CallInv.retire hI hhf ho h1 hn
            have hE₀ : EntryOK A ⟨F.ext, (f, n) :: F.reserved⟩ (fun _ => False)
                ((fixed ++ args.take (ar - fixed.length)) ++ args.drop (ar - fixed.length)) (V.retire f n) rd₀ :=
              CallInv.of_held (fun q => by rw [← hsplit]; exact argRefs_release hp args q) hI₀
            obtain ⟨hE₂, hg⟩ := EntryOK.call hE₀ hL hpost
            obtain ⟨-, -, rfl, hw⟩ := hret
            exact ⟨CallInv.unreserve hE₂ hnot hw, hg⟩
          · rename_i h1
            simp only [h1, ↓reduceIte] at hret
            have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn ar fixed).refs)
              (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
            have hE₀ : EntryOK A F (fun _ => False) ((fixed ++ args.take (ar - fixed.length)) ++ (f :: args.drop (ar - fixed.length))) V₀ rd₀ :=
              CallInv.of_held (fun q => by
                have e1 := argRefs_release (fn := fn) (ar := ar) (fixed := fixed) hp args q
                have e2 := argRefs_append (fixed ++ args.take (ar - fixed.length)) (f :: args.drop (ar - fixed.length)) q
                have e3 := argRefs_append (fixed ++ args.take (ar - fixed.length)) (args.drop (ar - fixed.length)) q
                rw [← hsplit] at e3
                have e4 : argRefs (f :: args.drop (ar - fixed.length)) q = argRefs (args.drop (ar - fixed.length)) q + if q = f then 1 else 0 := by
                  simp only [argRefs, List.count_cons]
                  by_cases hq : IsScalar q
                  · have : q ≠ f := fun e => hp (e ▸ hq)
                    simp [hq, this]
                  · by_cases hqf : q = f
                    · subst hqf; simp [hq]
                    · simp [hq, hqf, Ne.symm hqf]
                have : (if q = f then 1 else 0) ≤ argRefs (f :: args) q := by
                  split
                  · subst_vars; exact hhf
                  · exact Nat.zero_le _
                rw [e2, e4]; omega) hI₁
            obtain ⟨hE₂, hg⟩ := EntryOK.call hE₀ hL hpost
            have hh₂ : 0 < argRefs (g :: f :: args.drop (ar - fixed.length)) f := argRefs_pos (by simp) hp
            have hI₃ := (CallStep.inv_drop (s := CallState.entry (g :: f :: args.drop (ar - fixed.length)) V₂ rd₂)
              hE₂ hh₂ hret).1
            refine ⟨CallInv.of_held (fun q => ?_) hI₃, hg⟩
            simp only [CallState.entry, argRefs, List.count_cons]
            by_cases hq : IsScalar q
            · simp [hq]
            · by_cases hqf : q = f
              · subst hqf; simp [hq]
              · simp [hq, hqf, Ne.symm hqf]

/-- **`Apply` keeps the invariant**, and so the view's consistency at
the profile (`AllocView.WF A`): every return of `lean_apply_n(f, args)`
from an entry state on `f` and the arguments, with every callee legal
under `E` and `E` granting packable blocks. -/
theorem Apply.entryOK {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.Legal E S)
    (hpk : E.Packable) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply S E f args V rd (.ok (r, V', rd'))) : EntryOK A F (fun _ => False) [r] V' rd' :=
  (ApplyAux.entryOK hS hpk _ hI.no_globals h.2).1

/-- `Apply` keeps `AllocView.WF A`. -/
theorem Apply.wf {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.Legal E S)
    (hpk : E.Packable) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply S E f args V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (Apply.entryOK hS hpk hI h).wf

end LeanObjectModel
