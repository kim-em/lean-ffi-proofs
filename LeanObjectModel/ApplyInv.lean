/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.FixArgsEntry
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

The premises on the callees are `CodeSpecs.Legal E S`, each spec in `S`
legal under `E` at every entry state in its domain on 64-bit argument
words (an argument word past `2 ^ 64` is outside it: `CallPost` asks a
returned word below `2 ^ 64`, which the identity's return of its
argument would not be), and that the globals each declares are among
the caller's (`G`, a global environment's `Γ.roots`), which the caller's
frame holds through the call (`CallInv.globals`). The premise on the
environment is that it grants packable fresh blocks (`Packable`, the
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
entry state in its domain: from any frame, on 64-bit argument words
(the ABI's, as `CodeSpec.Accepts1` asks), a state satisfying the entry
conditions (`EntryOK`) at which the spec's precondition holds. This is
what a closure's code obeys (the closure-argument premise, PLAN.md), at
the environment the adapter's allocator refines. -/
def CodeSpecs.Legal (E : RuntimeEnv A) (S : CodeSpecs) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ (F : CallFrame) args V rd, (∀ w ∈ args, w < addrSpace) →
    EntryOK A F spec.globals args V rd → spec.Pre args V rd → spec.Legal E args V rd

/-- **Every code spec of `S` is legal with its exchanges admitted**
(trusted, docs/TRUST.md), at every entry state in its domain, as
`CodeSpecs.Legal` asks with `CodeSpec.LegalX` for `CodeSpec.Legal`: the
closure-argument premise for codes that may exchange references.
`CodeSpecs.Legal` gives it (`CodeSpecs.Legal.legalX`). -/
def CodeSpecs.LegalX (E : RuntimeEnv A) (S : CodeSpecs) : Prop :=
  ∀ fn spec, S fn = some spec → ∀ (F : CallFrame) args V rd, (∀ w ∈ args, w < addrSpace) →
    EntryOK A F spec.globals args V rd → spec.Pre args V rd → spec.LegalX E args V rd

/-- A legal table is legal with exchanges admitted. -/
theorem CodeSpecs.Legal.legalX {E : RuntimeEnv A} {S : CodeSpecs} (h : CodeSpecs.Legal E S) :
    CodeSpecs.LegalX E S :=
  fun fn spec hs F args V rd hw hE hpre => (h fn spec hs F args V rd hw hE hpre).legalX

/-- An environment whose fresh grants are packable: every positive-size
block `E.Fresh` hands out (`CallStep.alloc`'s, which a call may publish)
has a base the runtime's worklist can link (`Packable`). Its free-only
reservations (`E.Reserve`) are never published, and are not asked to
be. -/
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
whose globals `G` include the spec's returns to an entry state on the
result and `rest` with the same globals (`SCallPost.entryOK_result_of`): the tokens of
`rest` stay with the frame through the call (`CallInv.frame_out`) and
come back after it (`CallInv.frame_in`), what they reach kept in a
drop's storage (`SCallPost.keeps_dropStorage_of`). -/
theorem EntryOK.call {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hI : EntryOK A F G (l ++ rest) V₀ rd₀) (hsub : ∀ q, spec.globals q → G q)
    (hL : ∀ F', EntryOK A F' spec.globals l V₀ rd₀ → spec.Legal E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂))) :
    EntryOK A F G (g :: rest) V₂ rd₂ ∧ g < addrSpace := by
  have hI' : CallInv A F G ⟨V₀, rd₀, fun q => argRefs l q + argRefs rest q, [], []⟩ :=
    CallInv.of_held (fun q => argRefs_append l rest q) hI
  have hEG : EntryOK A ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ G l V₀ rd₀ :=
    hI'.frame_out
  have hE : EntryOK A ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ spec.globals l V₀ rd₀ :=
    hEG.restrictGlobals hsub
  obtain ⟨io, hx⟩ := hpost
  have hcp := (hL _ hE io _ hx).1
  have hS : DropStorage V₀ (0 < argRefs rest ·) := fun c hc =>
    hI.storage c (hc.mono_roots fun q (hq : 0 < argRefs rest q) => .inl (by
      show 0 < argRefs (l ++ rest) q; rw [argRefs_append]; omega))
  have hS₂ := SCallPost.keeps_dropStorage_of (R := (0 < argRefs rest ·))
    (fun q (hq : 0 < argRefs rest q) => by dsimp only; omega) hE hcp hS
  have hE₂ := SCallPost.entryOK_result_of hEG hsub hcp
  have h := CallInv.frame_in (e := argRefs rest) hE₂ hI.globals hS₂
  exact ⟨CallInv.of_held (fun q => (argRefs_append [g] rest q).symm) h, hcp.1.1⟩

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

/-- `fix_args`'s result is packable when the environment's fresh blocks
are (`RuntimeEnv.Packable`; in a profile no wider than `2 ^ 48`,
`RuntimeEnv.packable_of_le`). -/
theorem FixArgs.packable {E : RuntimeEnv A} {f r : Nat} {args : List Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hpk : E.Packable) (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    Packable r := by
  obtain ⟨_, _, _, _, _, hfr, _⟩ := h
  exact hpk r _ hfr.1 hfr.2.1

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
on the result, with the same globals, when every callee is legal under
`E` (`CodeSpecs.Legal`) and declares only globals among `G`, and `E`
grants packable fresh blocks. -/
theorem ApplyAux.entryOK {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) :
    ∀ (fuel : Nat) {F : CallFrame} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader},
      (∀ w ∈ args, w < addrSpace) →
      EntryOK A F G (f :: args) V rd → ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      EntryOK A F G [r] V' rd' ∧ (r = f ∨ r < addrSpace)
  | 0, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, F, f, r, args, V, V', rd, rd', hargs, hI, h => by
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
      have hfix : ∀ w ∈ fixed, w < addrSpace := fun w hw =>
        (hI.wf.1.objAt ho).2.1.2.2.2.2.2.1 w (by simpa [ObjBody.fields] using hw)
      have hfa : ∀ k, ∀ w ∈ fixed ++ args.take k, w < addrSpace := fun k w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hfix w hw
        · exact hargs w (List.mem_of_mem_take hw)
      split at h
      · exact ⟨(FixArgs.entryOK hI hp ho (FixArgs.packable hpk h) h).1, .inr (FixArgs.result_lt h)⟩
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        obtain ⟨hE₁, -⟩ := ReleaseClosure.entryOK hI hp ho hrel
        have := EntryOK.call (rest := []) (by simpa using hE₁) (hSG fn spec hs)
          (fun F' hE => hS fn spec hs F' _ _ _ (fun w hw => by
            rcases List.mem_append.mp hw with hw | hw
            · exact hfix w hw
            · exact hargs w hw) hE hpre) (by simpa using hpost)
        exact ⟨by simpa using this.1, .inr this.2⟩
      · rename_i rf _
        obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        have hsplit : fixed ++ args = (fixed ++ args.take (ar - fixed.length)) ++ args.drop (ar - fixed.length) := by
          rw [List.append_assoc, List.take_append_drop]
        have hL : ∀ F', EntryOK A F' spec.globals (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ →
            spec.Legal E (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ := fun F' hE =>
              hS fn spec hs F' _ _ _ (hfa _) hE hpre
        have hhf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
        suffices hE : EntryOK A F G (g :: args.drop (ar - fixed.length)) V₃ rd₃ ∧ g < addrSpace by
          have ih := ApplyAux.entryOK hS hSG hpk fuel (fun w hw => hargs w (List.mem_of_mem_drop hw)) hE.1 happ
          exact ⟨ih.1, .inr (ih.2.elim (fun e => e ▸ hE.2) id)⟩
        unfold OverCall at hcall
        unfold OverReturn at hret
        cases rf with
        | true =>
          simp only [ite_true] at hcall hret
          obtain ⟨rfl, rfl⟩ := hret
          obtain ⟨hE₀, -⟩ := ReleaseClosure.entryOK hI hp ho hcall
          exact EntryOK.call (hsplit ▸ hE₀) (hSG fn spec hs) hL hpost
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hcall hret
          split at hcall
          · rename_i h1
            obtain ⟨hn, -, rfl, rfl⟩ := hcall
            simp only [h1, ↓reduceIte] at hret
            obtain ⟨hI₀, hnot⟩ := CallInv.retire hI hhf ho h1 hn
            have hE₀ : EntryOK A ⟨F.ext, (f, n) :: F.reserved⟩ G
                ((fixed ++ args.take (ar - fixed.length)) ++ args.drop (ar - fixed.length)) (V.retire f n) rd₀ :=
              CallInv.of_held (fun q => by rw [← hsplit]; exact argRefs_release hp args q) hI₀
            obtain ⟨hE₂, hg⟩ := EntryOK.call hE₀ (hSG fn spec hs) hL hpost
            obtain ⟨-, -, rfl, hw⟩ := hret
            exact ⟨CallInv.unreserve hE₂ hnot hw, hg⟩
          · rename_i h1
            simp only [h1, ↓reduceIte] at hret
            have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn ar fixed).refs)
              (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
            have hE₀ : EntryOK A F G ((fixed ++ args.take (ar - fixed.length)) ++ (f :: args.drop (ar - fixed.length))) V₀ rd₀ :=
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
            obtain ⟨hE₂, hg⟩ := EntryOK.call hE₀ (hSG fn spec hs) hL hpost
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
from an entry state on `f` and the arguments, the arguments 64-bit
words, with every callee legal under `E` and declaring only globals
among the caller's `G`, and `E` granting packable fresh blocks. -/
theorem Apply.entryOK {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply S E f args V rd (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' :=
  (ApplyAux.entryOK hS hSG hpk _ hargs hI h.2).1

/-- `Apply` keeps `AllocView.WF A`. -/
theorem Apply.wf {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply S E f args V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (Apply.entryOK hS hSG hpk hargs hI h).wf

/-! ## Forcing a thunk -/

/-- `DropStorage` survives replacing the body of the object at `a`, with
its header kept, when the new body's references are reachable from the
roots and its allocator backing follows from the old one's. -/
theorem DropStorage.setBody {V : AllocView} {R : Nat → Prop} {a : Nat} {hdr : ObjHdr} {b b' : ObjBody}
    (hS : DropStorage V R) (ha : V.heap a = some (hdr, b))
    (hab : AllocBacked V a (hdr, b) → AllocBacked V a (hdr, b'))
    (hb' : ∀ q ∈ b'.refs, Reachable V.heap R q) :
    DropStorage { V with heap := V.heap.set a (hdr, b') } R := by
  have hH' : ∀ c, V.heap.set a (hdr, b') c = if c = a then some (hdr, b') else V.heap c := fun _ => rfl
  intro c hc o' ho' ht
  have hr : Reachable V.heap R c := by
    refine hc.lift (fun q hq => .root hq) fun a' o b'' ha' hb'' hp => ?_
    dsimp only at ha'
    rw [hH'] at ha'
    split at ha'
    · cases ha'; exact hb' b'' hb''
    · exact .edge hp ha' hb''
  dsimp only at ho'
  rw [hH'] at ho'
  split at ho'
  · rename_i hca
    subst hca; cases ho'
    obtain ⟨h1, h2⟩ := hS c hr _ ha ht
    exact ⟨hab h1, h2⟩
  · exact hS c hr o' ho' ht

/-- An in-place change of the body of the object at `a`, at any count,
its header and extent kept, when the new view is consistent: the call's
tokens pay for the new body's references beyond the old body's, and the
old body's references the new one drops come back to the call as
tokens. What the old body reached is asked to be in a drop's domain
(`hst`), since its references may become the call's. -/
theorem CallInv.replaceBody {F : CallFrame} {G : Nat → Prop} {V : AllocView} {rd rd' : ByteReader}
    {held : Nat → Nat} {raw resv : List (Nat × Nat)} {a : Nat} {hdr : ObjHdr} {b b' : ObjBody}
    (hI : CallInv A F G ⟨V, rd, held, raw, resv⟩) (ha : V.heap a = some (hdr, b))
    (hwf : ({ V with heap := V.heap.set a (hdr, b') } : AllocView).WF A rd')
    (hab : AllocBacked V a (hdr, b) → AllocBacked V a (hdr, b'))
    (hle : ∀ q, b'.refs.count q ≤ held q + b.refs.count q)
    (hst : DropStorage V (· ∈ b.refs)) :
    CallInv A F G ⟨{ V with heap := V.heap.set a (hdr, b') }, rd',
      fun q => held q + b.refs.count q - b'.refs.count q, raw, resv⟩ := by
  have hH' : ∀ c, V.heap.set a (hdr, b') c = if c = a then some (hdr, b') else V.heap c := fun _ => rfl
  have hlive' : ∀ c, V.heap.Live c → (V.heap.set a (hdr, b')).Live c := fun c hc => by
    by_cases hca : c = a
    · subst hca; simp [LeanHeap.Live, hH']
    · simpa [LeanHeap.Live, hH', hca] using hc
  have hcl := hI.wf.1.2.1
  refine ⟨hwf, ?_, fun q hq => hlive' q ?_, fun q hq => hlive' q (hI.ext_live q hq), hI.globals,
    hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, ?_, hI.resv_nodup, hI.resv_pending,
    hI.resv_raw, hI.reserved_resv⟩
  · obtain ⟨S, hS, hb⟩ := hI.sound
    have haS : a ∈ S := hS.2 a (by simp [ha])
    have hS' : Support (V.heap.set a (hdr, b')) S := ⟨hS.1, fun c hc => by
      by_cases hca : c = a
      · subst hca; exact haS
      · exact hS.2 c (by simpa [hH', hca] using hc)⟩
    have hedge : ∀ x, edgesFrom (V.heap.set a (hdr, b')) S x + b.refs.count x =
        edgesFrom V.heap S x + b'.refs.count x := fun x => by
      have := edgesFrom_update (H := V.heap) (H' := V.heap.set a (hdr, b')) (x := x) hS.1 haS
        fun c hca => by simp [hH', hca]
      simpa [ha, hH'] using this
    refine ⟨S, hS', fun c oc n hc hn => ?_⟩
    have hec := hedge c
    have hlec := hle c
    obtain ⟨oc₀, hc0, hh⟩ : ∃ oc₀, V.heap c = some oc₀ ∧ oc₀.1 = oc.1 := by
      dsimp only at hc
      rw [hH'] at hc
      split at hc
      · rename_i hca; subst hca; cases hc; exact ⟨_, ha, rfl⟩
      · exact ⟨oc, hc, rfl⟩
    have h2 := hb c oc₀ n hc0 (by rw [hh]; exact hn)
    dsimp only at h2 ⊢
    omega
  · dsimp only at hq
    by_cases h0 : 0 < held q
    · exact hI.held_live q h0
    · exact hcl a _ ha q (List.count_pos_iff.mp (show 0 < b.refs.count q by omega))
  · have hst₀ : DropStorage V (fun q => (0 < held q ∨ G q) ∨ q ∈ b.refs) := fun c hc =>
      hc.or_roots.elim (hI.storage c) (hst c)
    have hS' := hst₀.setBody ha hab fun q hq => by
      have h1 := List.count_pos_iff.mpr hq
      have h2 := hle q
      by_cases h0 : 0 < held q
      · exact .root (.inl (.inl h0))
      · exact .root (.inr (List.count_pos_iff.mp (by omega)))
    refine fun c hc => hS' c (hc.mono_roots fun q hq => ?_)
    rcases hq with hq | hq
    · dsimp only at hq
      by_cases h0 : 0 < held q
      · exact .inl (.inl h0)
      · exact .inr (List.count_pos_iff.mp (by omega))
    · exact .inl (.inr hq)

/-- `lean_inc_ref_n(a, n)` keeps the invariant for an object the call
cannot read (`CallStep.inv_retain` asks that it can) when what it
reaches is in a drop's domain: the call gains the references. -/
theorem CallInv.incRefN_of {F : CallFrame} {G : Nat → Prop} {s : CallState} {a n : Nat} {V' : AllocView}
    {rd' : ByteReader} (hI : CallInv A F G s) (hS : DropStorage s.view (· = a))
    (h : IncRefN a n s.view s.bytes (.ok (V', rd'))) :
    CallInv A F G ⟨V', rd', fun q => s.held q + (if q = a then n else 0), s.raw, s.resv⟩ := by
  have hwf := hI.wf.incRefN h
  have hB := (IncRefN.rcBalanced hI.wf h).1
  have hS' := RCSoundMT.of_rcBalanced hI.sound hB fun x => Nat.zero_le _
  obtain ⟨oa, ha, rfl, -, -⟩ := h
  have hlive : ∀ c, (s.view.heap.setRc a (incRefN oa.1.rc n)).Live c ↔ s.view.heap.Live c :=
    fun c => setRc_live
  refine ⟨hwf, hS'.mono fun x hx => ?_, fun q hq => ?_, fun q hq => (hlive q).mpr (hI.ext_live q hq),
    hI.globals, hI.raw_nodup, hI.raw_pending, hI.raw_packable, hI.reserved, ?_, hI.resv_nodup,
    hI.resv_pending, hI.resv_raw, hI.reserved_resv⟩
  · have : s.view.heap x ≠ none := by
      have := (hlive x).mp hx; simp only [LeanHeap.Live] at this
      intro h0; rw [h0] at this; cases this
    simp only [this, ite_false]; omega
  · simp only at hq
    refine (hlive q).mpr ?_
    by_cases hqa : q = a
    · subst hqa; simp [LeanHeap.Live, ha]
    · simp only [hqa, ite_false, Nat.add_zero] at hq; exact hI.held_live q hq
  · have hS₀ : DropStorage s.view (fun q => (0 < s.held q ∨ G q) ∨ q = a) := fun c hc =>
      hc.or_roots.elim (hI.storage c) (hS c)
    refine hS₀.transfer (Q := fun _ => False) (fun c hc => .inl ?_) (fun _ _ h => h.elim)
      (fun c o' ho' ht _ _ => ?_) fun c n' _ _ hn => hn
    · refine hc.lift (fun c hc => ?_) fun a' o' b ha' hb hp => ?_
      · simp only at hc
        rcases hc with hc | hc
        · by_cases hca : c = a
          · exact .root (.inr hca)
          · simp only [hca, ite_false, Nat.add_zero] at hc; exact .root (.inl (.inl hc))
        · exact .root (.inl (.inr hc))
      · obtain ⟨o₀, h0, hb0, -, -⟩ := setRc_some ha'
        exact .edge hp h0 (hb0 ▸ hb)
    · obtain ⟨o₀, h0, hb0, he0, hne⟩ := setRc_some ho'
      refine ⟨o₀, h0, ?_, hb0, he0⟩
      by_cases hca : c = a
      · subst hca
        rw [ha] at h0; cases h0
        simp only [LeanHeap.setRc, ite_true, ha, Option.map_some, Option.some.injEq] at ho'
        subst ho'
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ht
        obtain ⟨m₀, hm₀, -⟩ := (incRefN_countStep (Obj.rcRange (hI.wf.1.1 c oa ha).2.1) n).logical
          (n' := m) hm
        simp [hm₀]
      · rw [hne hca] at ht; exact ht

/-- Storing a forced thunk's value (`m_value`, offset 8) in a thunk with
both slots null keeps the view consistent, when the value is a word
and, unless a tagged scalar or null, an object of the view. -/
theorem AllocView.WF.setThunkValue {V : AllocView} {rd rd' : ByteReader} {t : Nat} {hdr : ObjHdr}
    {size r : Nat} (hV : V.WF A rd) (ht : V.heap t = some (hdr, .sealed .thunk size [0, 0]))
    (hw : WritesOnly rd rd' (t + 8) 8) (hv : WordAt rd' (t + 8) r) (hr : r < addrSpace)
    (hlive : ¬ IsScalar r → r ≠ 0 → V.heap.Live r) :
    (V.setThunk t hdr size r 0).WF A rd' := by
  obtain ⟨haddr, hwf, hhdr, hbody⟩ := hV.1.objAt ht
  have hsz : size = 24 := hwf.2.2.2.2.2.2.2.2.1
  subst hsz
  have hag : Agree rd rd' t 8 := fun x _ hx => hw x (.inl (by omega))
  have hag2 : Agree rd rd' (t + 16) 8 := fun x hx _ => hw x (.inr (by omega))
  have hwo : WritesOnly rd rd' t (Obj.extent (hdr, .sealed .thunk 24 [0, 0])) := fun x hx =>
    hw x (by simp only [Obj.extent] at hx; omega)
  refine hV.replace ht rfl hwo ⟨haddr, ?_, ?_, ?_⟩ (fun q hq => ?_)
  · obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hwf
    refine ⟨h1, h2, h3, h4, h5, fun w hw' => ?_, h7⟩
    simp only [ObjBody.fields, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact hr
    · simp [addrSpace]
  · exact BytesAt.frame hag (Nat.le_refl _) (by simp [hdrBytes_length]) hhdr
  · have hb : WordsAt rd (t + 8) [0, 0] := hbody
    simp only [BodyAt, WordsAt, wordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb ⊢
    rw [BytesAt.append] at hb ⊢
    have e1 : t + 8 + (leBytes 8 r).length = t + 16 := by simp
    have e0 : t + 8 + (leBytes 8 0).length = t + 16 := by simp
    rw [e0] at hb; rw [e1]
    exact ⟨hv, BytesAt.frame hag2 (Nat.le_refl _) (by simp) hb.2⟩
  · simp only [ObjBody.refs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨rfl | rfl, h⟩
    · simp at h; exact hlive h.1 h.2
    · simp at h

/-- Nothing is reachable from no roots. -/
theorem Reachable.of_false {H : LeanHeap} {R : Nat → Prop} (hR : ∀ q, ¬ R q) {c : Nat}
    (h : Reachable H R c) : False :=
  h.lift (P := fun _ => False) (fun q hq => hR q hq) fun _ _ _ _ _ h => h

/-- **Forcing keeps the invariant**: `lean_thunk_get_core`'s
single-threaded path on an unforced thunk `t`, from an entry state of a
call holding no tokens (the thunk is borrowed, held by the frame or
reached from it), whose reach is in a drop's domain, ends in an entry
state of the same kind, when every callee is legal under `E` and
declares only globals among `G`, and `E` grants packable fresh blocks:
the thunk's closure slot passes its reference to the application (`CallInv.replaceBody`), the application keeps the
invariant (`ApplyAux.entryOK`), and its result's reference passes to the
thunk's value slot. The value's reach is in a drop's domain too. -/
theorem ThunkForce.entryOK {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    EntryOK A F G [] V' rd' ∧ (¬ IsScalar r → DropStorage V' (· = r)) := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  have hV := hI.wf
  have hcA : c < addrSpace := (hV.1.objAt ht).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])
  -- the closure slot cleared: its reference is the call's
  have hwf₁ : (V.setThunk t hdr size 0 0).WF A rd₁ := hV.clearThunkSlot ht hw1 hz1
  have hst₁ : DropStorage V (· ∈ (ObjBody.sealed .thunk size [0, c]).refs) := fun x hx =>
    hst x (hx.lift (P := Reachable V.heap (· = t)) (fun q hq => .edge (.root rfl) ht hq)
      fun _ _ _ ha hb hp => .edge hp ha hb)
  have hI₁ := CallInv.replaceBody (b' := .sealed .thunk size [0, 0])
    (hI : CallInv A F G ⟨V, rd, argRefs [], [], []⟩) ht hwf₁ id (fun q => by simp [ObjBody.refs]) hst₁
  have hE₁ : EntryOK A F G [c, box 0] (V.setThunk t hdr size 0 0) rd₁ := by
    refine CallInv.of_held (fun q => ?_) hI₁
    have hb0 : q ≠ box 0 ∨ IsScalar q := by
      by_cases hq : IsScalar q
      · exact .inr hq
      · exact .inl fun e => hq (e ▸ box_isScalar 0)
    by_cases hq : IsScalar q
    · simp [argRefs, ObjBody.refs, hq]
      refine List.count_eq_zero.mpr fun hm => ?_
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      rw [List.mem_singleton] at hm1
      subst hm1
      simp [hq] at hm2
    · have hqb : q ≠ box 0 := hb0.resolve_right hq
      by_cases hqc : q = c
      · subst hqc; simp [argRefs, ObjBody.refs, hq, hc0, Ne.symm hqb]
      · simp [argRefs, ObjBody.refs, hq, Ne.symm hqc, Ne.symm hqb]
        exact List.count_eq_zero.mpr fun hm => hqc (List.mem_singleton.mp (List.mem_filter.mp hm).1)
  -- the application
  have hA := ApplyAux.entryOK hS hSG hpk _ (fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega) hE₁ happ.2
  have hrA : r < addrSpace := hA.2.elim (fun e => e ▸ hcA) id
  have hI₂ : CallInv A F G ⟨V₂, rd₂, argRefs [r], [], []⟩ := hA.1
  have hheld : ¬ IsScalar r → 0 < argRefs [r] r := fun hns => by simp [argRefs, hns]
  have hr0 : ¬ IsScalar r → r ≠ 0 := fun hns e => by
    have hl := hI₂.held_live r (hheld hns)
    subst e
    simp only [LeanHeap.Live] at hl
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hl
    exact (hI₂.wf.1.objAt ho).1.1 rfl
  -- the value stored: the result's reference is the thunk's
  have hwf₂ : (V₂.setThunk t hdr₂ size r 0).WF A rd' :=
    hI₂.wf.setThunkValue ht2 hw2 hv2 hrA fun hns _ => hI₂.held_live r (hheld hns)
  have hrefs : ∀ q, (ObjBody.sealed .thunk size [r, 0]).refs.count q = argRefs [r] q := fun q => by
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
  have hI₃ := CallInv.replaceBody (b' := .sealed .thunk size [r, 0]) hI₂ ht2 hwf₂ id
    (fun q => by rw [hrefs q]; omega)
    (fun x hx => (Reachable.of_false (fun q hq => by simp [ObjBody.refs] at hq) hx).elim)
  refine ⟨CallInv.of_held (fun q => ?_) hI₃, fun hns => ?_⟩
  · rw [hrefs q]; simp [argRefs, ObjBody.refs]
  · have hS₂ := hI₂.storage.setBody (b' := .sealed .thunk size [r, 0]) ht2 id fun q hq => by
      rw [← List.count_pos_iff, hrefs q] at hq
      exact .root (.inl hq)
    exact fun x hx => hS₂ x (hx.mono_roots fun q hq => .inl (hq ▸ hheld hns))

/-- `lean_thunk_get` keeps the invariant: a forced thunk's value is read
with no effect, and an unforced one is forced (`ThunkForce.entryOK`). -/
theorem ThunkGetAny.entryOK {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    EntryOK A F G [] V' rd' ∧ (¬ IsScalar r → DropStorage V' (· = r)) := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.entryOK hS hSG hpk hI hst h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨hdr', size', c', hth', hr0, hV', hrd'⟩ := h
    subst V' rd'
    rw [hth] at hth'
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sealed.injEq, List.cons.injEq] at hth'
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hth'
    refine ⟨hI, fun hns x hx => hst x (hx.lift (P := Reachable V.heap (· = t))
      (fun q hq => .edge (.root rfl) hth ?_) fun _ _ _ ha hb hp => .edge hp ha hb)⟩
    subst hq
    simp [ObjBody.refs, hns, hr0]

/-- `lean_thunk_get_own` keeps the invariant: `lean_thunk_get`, then the
increment, which gives the call the result's reference. -/
theorem ThunkGetOwn.entryOK {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨hI₁, hS₁⟩ := ThunkGetAny.entryOK hS hSG hpk hI hst hget
  simp only [Inc] at hinc
  split at hinc
  · rename_i hr
    obtain ⟨rfl, rfl⟩ := hinc
    exact CallInv.of_held (fun q => by
      simp only [argRefs]
      split
      · rfl
      · exact (List.count_eq_zero.mpr fun hm => by
          simp only [List.mem_singleton] at hm; subst hm; contradiction).symm) hI₁
  · rename_i hr
    have := CallInv.incRefN_of (s := CallState.entry [] V₁ rd₁) (n := 1) hI₁ (hS₁ hr) hinc
    refine CallInv.of_held (fun q => ?_) this
    simp only [CallState.entry, argRefs, List.count_singleton, List.count_nil]
    by_cases hq : IsScalar q
    · have : q ≠ r := fun e => hr (e ▸ hq)
      simp [hq, this]
    · by_cases hqr : q = r
      · subst hqr; simp [hq]
      · simp [hq, hqr, Ne.symm hqr]

/-- Forcing keeps `AllocView.WF A`. -/
theorem ThunkForce.wf {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (ThunkForce.entryOK hS hSG hpk hI hst h).1.wf

/-- `lean_thunk_get` keeps `AllocView.WF A`. -/
theorem ThunkGetAny.wf {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (ThunkGetAny.entryOK hS hSG hpk hI hst h).1.wf

/-- `lean_thunk_get_own` keeps `AllocView.WF A`. -/
theorem ThunkGetOwn.wf {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.Legal E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (ThunkGetOwn.entryOK hS hSG hpk hI hst h).wf

/-! ## Codes with ref exchanges (REFST-APPLY)

The results above for a table whose codes may exchange references
(`CodeSpecs.LegalX`). They ask nothing of the refs exchanged: an exchange
keeps the invariant and a drop's storage over the reach of roots the
frame holds (`SCallPostX.keeps_dropStorage_of`,
`SCallPostX.entryOK_result_of`). -/

/-- `EntryOK.call` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem EntryOK.callX {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {spec : CodeSpec}
    {l rest : List Nat} {V₀ V₂ : AllocView} {rd₀ rd₂ : ByteReader} {g : Nat}
    (hI : EntryOK A F G (l ++ rest) V₀ rd₀) (hsub : ∀ q, spec.globals q → G q)
    (hL : ∀ F', EntryOK A F' spec.globals l V₀ rd₀ → spec.LegalX E l V₀ rd₀)
    (hpost : spec.Post l V₀ rd₀ (.ok (g, V₂, rd₂))) :
    EntryOK A F G (g :: rest) V₂ rd₂ ∧ g < addrSpace := by
  have hI' : CallInv A F G ⟨V₀, rd₀, fun q => argRefs l q + argRefs rest q, [], []⟩ :=
    CallInv.of_held (fun q => argRefs_append l rest q) hI
  have hEG : EntryOK A ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ G l V₀ rd₀ :=
    hI'.frame_out
  have hE : EntryOK A ⟨fun q => F.ext q + argRefs rest q, F.reserved⟩ spec.globals l V₀ rd₀ :=
    hEG.restrictGlobals hsub
  obtain ⟨io, hx⟩ := hpost
  have hcp := (hL _ hE io _ hx).1
  have hS : DropStorage V₀ (0 < argRefs rest ·) := fun c hc =>
    hI.storage c (hc.mono_roots fun q (hq : 0 < argRefs rest q) => .inl (by
      show 0 < argRefs (l ++ rest) q; rw [argRefs_append]; omega))
  have hS₂ := SCallPostX.keeps_dropStorage_of (R := (0 < argRefs rest ·))
    (fun q (hq : 0 < argRefs rest q) => by dsimp only; omega) hE hcp hS
  have hE₂ := SCallPostX.entryOK_result_of hEG hsub hcp
  have h := CallInv.frame_in (e := argRefs rest) hE₂ hI.globals hS₂
  exact ⟨CallInv.of_held (fun q => (argRefs_append [g] rest q).symm) h, hcp.1.1⟩

/-- `ApplyAux.entryOK` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ApplyAux.entryOKX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) :
    ∀ (fuel : Nat) {F : CallFrame} {f r : Nat} {args : List Nat} {V V' : AllocView}
      {rd rd' : ByteReader},
      (∀ w ∈ args, w < addrSpace) →
      EntryOK A F G (f :: args) V rd → ApplyAux S E fuel f args V rd (.ok (r, V', rd')) →
      EntryOK A F G [r] V' rd' ∧ (r = f ∨ r < addrSpace)
  | 0, _, _, _, _, _, _, _, _, _, _, h => h.elim
  | fuel + 1, F, f, r, args, V, V', rd, rd', hargs, hI, h => by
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
      have hfix : ∀ w ∈ fixed, w < addrSpace := fun w hw =>
        (hI.wf.1.objAt ho).2.1.2.2.2.2.2.1 w (by simpa [ObjBody.fields] using hw)
      have hfa : ∀ k, ∀ w ∈ fixed ++ args.take k, w < addrSpace := fun k w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hfix w hw
        · exact hargs w (List.mem_of_mem_take hw)
      split at h
      · exact ⟨(FixArgs.entryOK hI hp ho (FixArgs.packable hpk h) h).1, .inr (FixArgs.result_lt h)⟩
      · obtain ⟨spec, hs, V₁, rd₁, hrel, hpre, hpost⟩ := h
        obtain ⟨hE₁, -⟩ := ReleaseClosure.entryOK hI hp ho hrel
        have := EntryOK.callX (rest := []) (by simpa using hE₁) (hSG fn spec hs)
          (fun F' hE => hS fn spec hs F' _ _ _ (fun w hw => by
            rcases List.mem_append.mp hw with hw | hw
            · exact hfix w hw
            · exact hargs w hw) hE hpre) (by simpa using hpost)
        exact ⟨by simpa using this.1, .inr this.2⟩
      · rename_i rf _
        obtain ⟨spec, hs, n, V₀, rd₀, hcall, hpre, hpost⟩ := h
        rcases hpost with ⟨-, hab⟩ | ⟨g, V₂, rd₂, V₃, rd₃, hpost, hret, happ⟩
        · cases hab
        have hsplit : fixed ++ args = (fixed ++ args.take (ar - fixed.length)) ++ args.drop (ar - fixed.length) := by
          rw [List.append_assoc, List.take_append_drop]
        have hL : ∀ F', EntryOK A F' spec.globals (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ →
            spec.LegalX E (fixed ++ args.take (ar - fixed.length)) V₀ rd₀ := fun F' hE =>
              hS fn spec hs F' _ _ _ (hfa _) hE hpre
        have hhf : 0 < argRefs (f :: args) f := argRefs_pos List.mem_cons_self hp
        suffices hE : EntryOK A F G (g :: args.drop (ar - fixed.length)) V₃ rd₃ ∧ g < addrSpace by
          have ih := ApplyAux.entryOKX hS hSG hpk fuel (fun w hw => hargs w (List.mem_of_mem_drop hw)) hE.1 happ
          exact ⟨ih.1, .inr (ih.2.elim (fun e => e ▸ hE.2) id)⟩
        unfold OverCall at hcall
        unfold OverReturn at hret
        cases rf with
        | true =>
          simp only [ite_true] at hcall hret
          obtain ⟨rfl, rfl⟩ := hret
          obtain ⟨hE₀, -⟩ := ReleaseClosure.entryOK hI hp ho hcall
          exact EntryOK.callX (hsplit ▸ hE₀) (hSG fn spec hs) hL hpost
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hcall hret
          split at hcall
          · rename_i h1
            obtain ⟨hn, -, rfl, rfl⟩ := hcall
            simp only [h1, ↓reduceIte] at hret
            obtain ⟨hI₀, hnot⟩ := CallInv.retire hI hhf ho h1 hn
            have hE₀ : EntryOK A ⟨F.ext, (f, n) :: F.reserved⟩ G
                ((fixed ++ args.take (ar - fixed.length)) ++ args.drop (ar - fixed.length)) (V.retire f n) rd₀ :=
              CallInv.of_held (fun q => by rw [← hsplit]; exact argRefs_release hp args q) hI₀
            obtain ⟨hE₂, hg⟩ := EntryOK.callX hE₀ (hSG fn spec hs) hL hpost
            obtain ⟨-, -, rfl, hw⟩ := hret
            exact ⟨CallInv.unreserve hE₂ hnot hw, hg⟩
          · rename_i h1
            simp only [h1, ↓reduceIte] at hret
            have hI₁ := CallInv.incEach hI (ws := (ObjBody.closure fn ar fixed).refs)
              (fun c hc => ⟨hI.wf.1.2.1 f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hcall
            have hE₀ : EntryOK A F G ((fixed ++ args.take (ar - fixed.length)) ++ (f :: args.drop (ar - fixed.length))) V₀ rd₀ :=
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
            obtain ⟨hE₂, hg⟩ := EntryOK.callX hE₀ (hSG fn spec hs) hL hpost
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

/-- `Apply.entryOK` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem Apply.entryOKX {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply S E f args V rd (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' :=
  (ApplyAux.entryOKX hS hSG hpk _ hargs hI h.2).1

/-- `Apply.wf` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem Apply.wfX {S : CodeSpecs} {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) (hargs : ∀ w ∈ args, w < addrSpace) (hI : EntryOK A F G (f :: args) V rd)
    (h : Apply S E f args V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (Apply.entryOKX hS hSG hpk hargs hI h).wf

/-- `ThunkForce.entryOK` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ThunkForce.entryOKX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) :
    EntryOK A F G [] V' rd' ∧ (¬ IsScalar r → DropStorage V' (· = r)) := by
  obtain ⟨hdr, size, c, ht, hc0, rd₁, hw1, hz1, V₂, rd₂, hdr₂, happ, ht2, rfl, hw2, hv2⟩ := h
  have hV := hI.wf
  have hcA : c < addrSpace := (hV.1.objAt ht).2.1.2.2.2.2.2.1 c (by simp [ObjBody.fields])
  -- the closure slot cleared: its reference is the call's
  have hwf₁ : (V.setThunk t hdr size 0 0).WF A rd₁ := hV.clearThunkSlot ht hw1 hz1
  have hst₁ : DropStorage V (· ∈ (ObjBody.sealed .thunk size [0, c]).refs) := fun x hx =>
    hst x (hx.lift (P := Reachable V.heap (· = t)) (fun q hq => .edge (.root rfl) ht hq)
      fun _ _ _ ha hb hp => .edge hp ha hb)
  have hI₁ := CallInv.replaceBody (b' := .sealed .thunk size [0, 0])
    (hI : CallInv A F G ⟨V, rd, argRefs [], [], []⟩) ht hwf₁ id (fun q => by simp [ObjBody.refs]) hst₁
  have hE₁ : EntryOK A F G [c, box 0] (V.setThunk t hdr size 0 0) rd₁ := by
    refine CallInv.of_held (fun q => ?_) hI₁
    have hb0 : q ≠ box 0 ∨ IsScalar q := by
      by_cases hq : IsScalar q
      · exact .inr hq
      · exact .inl fun e => hq (e ▸ box_isScalar 0)
    by_cases hq : IsScalar q
    · simp [argRefs, ObjBody.refs, hq]
      refine List.count_eq_zero.mpr fun hm => ?_
      obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
      rw [List.mem_singleton] at hm1
      subst hm1
      simp [hq] at hm2
    · have hqb : q ≠ box 0 := hb0.resolve_right hq
      by_cases hqc : q = c
      · subst hqc; simp [argRefs, ObjBody.refs, hq, hc0, Ne.symm hqb]
      · simp [argRefs, ObjBody.refs, hq, Ne.symm hqc, Ne.symm hqb]
        exact List.count_eq_zero.mpr fun hm => hqc (List.mem_singleton.mp (List.mem_filter.mp hm).1)
  -- the application
  have hA := ApplyAux.entryOKX hS hSG hpk _ (fun w hw => by
    simp only [List.mem_singleton] at hw; subst hw; unfold box addrSpace; omega) hE₁ happ.2
  have hrA : r < addrSpace := hA.2.elim (fun e => e ▸ hcA) id
  have hI₂ : CallInv A F G ⟨V₂, rd₂, argRefs [r], [], []⟩ := hA.1
  have hheld : ¬ IsScalar r → 0 < argRefs [r] r := fun hns => by simp [argRefs, hns]
  have hr0 : ¬ IsScalar r → r ≠ 0 := fun hns e => by
    have hl := hI₂.held_live r (hheld hns)
    subst e
    simp only [LeanHeap.Live] at hl
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hl
    exact (hI₂.wf.1.objAt ho).1.1 rfl
  -- the value stored: the result's reference is the thunk's
  have hwf₂ : (V₂.setThunk t hdr₂ size r 0).WF A rd' :=
    hI₂.wf.setThunkValue ht2 hw2 hv2 hrA fun hns _ => hI₂.held_live r (hheld hns)
  have hrefs : ∀ q, (ObjBody.sealed .thunk size [r, 0]).refs.count q = argRefs [r] q := fun q => by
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
  have hI₃ := CallInv.replaceBody (b' := .sealed .thunk size [r, 0]) hI₂ ht2 hwf₂ id
    (fun q => by rw [hrefs q]; omega)
    (fun x hx => (Reachable.of_false (fun q hq => by simp [ObjBody.refs] at hq) hx).elim)
  refine ⟨CallInv.of_held (fun q => ?_) hI₃, fun hns => ?_⟩
  · rw [hrefs q]; simp [argRefs, ObjBody.refs]
  · have hS₂ := hI₂.storage.setBody (b' := .sealed .thunk size [r, 0]) ht2 id fun q hq => by
      rw [← List.count_pos_iff, hrefs q] at hq
      exact .root (.inl hq)
    exact fun x hx => hS₂ x (hx.mono_roots fun q hq => .inl (hq ▸ hheld hns))

/-- `ThunkGetAny.entryOK` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ThunkGetAny.entryOKX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) :
    EntryOK A F G [] V' rd' ∧ (¬ IsScalar r → DropStorage V' (· = r)) := by
  obtain ⟨hdr, size, v, c, hth, h⟩ := h
  by_cases hv : v = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
    exact ThunkForce.entryOKX hS hSG hpk hI hst h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
    obtain ⟨hdr', size', c', hth', hr0, hV', hrd'⟩ := h
    subst V' rd'
    rw [hth] at hth'
    simp only [Option.some.injEq, Prod.mk.injEq, ObjBody.sealed.injEq, List.cons.injEq] at hth'
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hth'
    refine ⟨hI, fun hns x hx => hst x (hx.lift (P := Reachable V.heap (· = t))
      (fun q hq => .edge (.root rfl) hth ?_) fun _ _ _ ha hb hp => .edge hp ha hb)⟩
    subst hq
    simp [ObjBody.refs, hns, hr0]

/-- `ThunkGetOwn.entryOK` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ThunkGetOwn.entryOKX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) : EntryOK A F G [r] V' rd' := by
  obtain ⟨V₁, rd₁, hget, hinc⟩ := h
  obtain ⟨hI₁, hS₁⟩ := ThunkGetAny.entryOKX hS hSG hpk hI hst hget
  simp only [Inc] at hinc
  split at hinc
  · rename_i hr
    obtain ⟨rfl, rfl⟩ := hinc
    exact CallInv.of_held (fun q => by
      simp only [argRefs]
      split
      · rfl
      · exact (List.count_eq_zero.mpr fun hm => by
          simp only [List.mem_singleton] at hm; subst hm; contradiction).symm) hI₁
  · rename_i hr
    have := CallInv.incRefN_of (s := CallState.entry [] V₁ rd₁) (n := 1) hI₁ (hS₁ hr) hinc
    refine CallInv.of_held (fun q => ?_) this
    simp only [CallState.entry, argRefs, List.count_singleton, List.count_nil]
    by_cases hq : IsScalar q
    · have : q ≠ r := fun e => hr (e ▸ hq)
      simp [hq, this]
    · by_cases hqr : q = r
      · subst hqr; simp [hq]
      · simp [hq, hqr, Ne.symm hqr]

/-- `ThunkForce.wf` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ThunkForce.wfX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkForce S E t V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (ThunkForce.entryOKX hS hSG hpk hI hst h).1.wf

/-- `ThunkGetAny.wf` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ThunkGetAny.wfX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetAny S E t V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (ThunkGetAny.entryOKX hS hSG hpk hI hst h).1.wf

/-- `ThunkGetOwn.wf` for a table whose codes may exchange references
(`CodeSpecs.LegalX`), whatever refs they exchange. -/
theorem ThunkGetOwn.wfX {S : CodeSpecs} {E : RuntimeEnv A} {G : Nat → Prop} (hS : CodeSpecs.LegalX E S)
    (hSG : ∀ fn spec, S fn = some spec → ∀ q, spec.globals q → G q) (hpk : E.Packable) {F : CallFrame} {t r : Nat} {V V' : AllocView}
    {rd rd' : ByteReader} (hI : EntryOK A F G [] V rd) (hst : DropStorage V (· = t))
    (h : ThunkGetOwn S E t V rd (.ok (r, V', rd'))) : V'.WF A rd' :=
  (ThunkGetOwn.entryOKX hS hSG hpk hI hst h).wf

end LeanObjectModel
