/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.ClosureArity

/-!
# Under-application from a caller's entry state (milestone 5)

`fix_args` (apply.cpp:13-37) builds a fresh closure `r` holding `f`'s
fixed arguments followed by the new ones, and releases `f`. The runtime
copies the old fixed arguments, releases `f`, and only then writes the
new ones; the model (`FixArgs`) adds the whole closure before the
release, which no C intermediate state is, and the proof below is about
the model's steps, not an invariant at a C intermediate point. At the
model's view just after the new closure is added, the fixed arguments are referred
to by both `f` and `r` while their counts are not yet raised, so that
view is not one of sound counts. The proof moves the fresh closure past
the release's first step instead: an exclusive `f`'s free
(`FreeObject.after_addObj`) and a shared `f`'s increments
(`IncEach.after_addObj`) are each the same step on the view without the
new closure, followed by the closure's addition. Adding a closure built
from references the call holds keeps the call's invariant
(`CallInv.addObj`, an allocation then a publication). So
`FixArgs.entryOK`: from the caller's entry state on `f` and the
arguments, every successful `fix_args` leads to an entry state of a call
on the new closure alone, from the same frame, keeping the shapes of
what the new closure's fields reach and of what the frame reaches. The
new closure's address must be packable (`Packable r`; `ApplyInv.lean`'s
`FixArgs.packable` derives it from `RuntimeEnv.Packable`).

`applyUnderN` is under-application at any arity with heap arguments:
from a caller's entry state on a closure representing `g` uncurried
(`IsFunN` at `ts₁ ++ ts₂`) and words representing arguments `xs` of
`ts₁`, `lean_apply_n` returns a closure representing `g` applied to
`xs` (`IsFunN` at `ts₂`), under the old capture invariant with the
shapes of what the arguments reach.
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-- A block just allocated with an object's extent and then published as
that object is the object added. -/
theorem AllocView.publish_allocated (W : AllocView) (r : Nat) (o : Obj) :
    ({ W with pending := (r, o.extent) :: W.pending } : AllocView).publish r o = W.addObj r o := by
  cases W
  simp [AllocView.publish, AllocView.addObj]
  rfl

/-- Adding a fresh object `o` at a packable address, at count 1, built
from references the call holds, keeps the call's invariant: the
references move into its fields, and the call holds the one to it. This
is an allocation (`CallStep.inv_alloc`) followed by a publication
(`CallStep.inv_publish`). -/
theorem CallInv.addObj {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {W : AllocView}
    {rd rd' : ByteReader} {held : Nat → Nat} {r : Nat} {o : Obj}
    (hI : CallInv A F G ⟨W, rd, held, [], []⟩) (hpk : Packable r) (hfr : W.FreshBlock E o.extent r)
    (hw : WritesOnly rd rd' r o.extent) (ho : ObjAt A rd' r o) (h1 : o.1.rc = 1)
    (hle : ∀ q, o.2.refs.count q ≤ held q) :
    CallInv A F G ⟨W.addObj r o, rd', fun q => held q - o.2.refs.count q + (if q = r then 1 else 0),
      [], []⟩ := by
  have hal : W.Allocated E rd o.extent r { W with pending := (r, o.extent) :: W.pending } rd' :=
    ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2, rfl, hw⟩
  have hI₁ := (CallStep.inv_alloc (s := ⟨W, rd, held, [], []⟩) hI hpk hal).1
  have hI₂ : CallInv A F G ⟨({ W with pending := (r, o.extent) :: W.pending } : AllocView).publish r o,
      rd', fun q => held q - o.2.refs.count q + (if q = r then 1 else 0),
      ([(r, o.extent)] : List (Nat × Nat)).erase (r, o.extent), []⟩ :=
    (CallStep.inv_publish (s := ⟨_, rd', held, [(r, o.extent)], []⟩) hI₁ List.mem_cons_self ho h1 hle).1
  have e : ([(r, o.extent)] : List (Nat × Nat)).erase (r, o.extent) = [] := by simp
  rw [e, AllocView.publish_allocated] at hI₂
  exact hI₂

/-- `lean_free_object` of `f` after a fresh object `o` was added at `r`
is the free of `f` on the view without `o`, followed by `o`'s addition:
the freed block and the fresh one are apart. -/
theorem FreeObject.after_addObj {E : RuntimeEnv A} {V V' : AllocView} {rd rd₁ rd' : ByteReader}
    {f r : Nat} {o : Obj} (hfr : V.FreshBlock E o.extent r) (hrf : r ≠ f)
    (hw : WritesOnly rd rd₁ r o.extent) (ho : ObjAt A rd₁ r o)
    (h : FreeObject f (V.addObj r o) rd₁ (.ok (V', rd'))) :
    ∃ rdW, FreeObject f V rd (.ok (V.freeObj f, rdW)) ∧ V' = (V.freeObj f).addObj r o ∧
      (V.freeObj f).FreshBlock E o.extent r ∧ WritesOnly rdW rd' r o.extent ∧ ObjAt A rd' r o := by
  obtain ⟨of, n, hof, hn, rfl, hw'⟩ := h
  have hof' : V.heap f = some of := by
    simpa [AllocView.addObj, LeanHeap.set, Ne.symm hrf] using hof
  have hn' : (f, n) ∈ V.blocks := by
    simp only [AllocView.addObj, List.mem_cons, Prod.mk.injEq] at hn
    rcases hn with ⟨e, -⟩ | hn
    · exact absurd e (Ne.symm hrf)
    · exact hn
  obtain ⟨hpos, hE, hok, hH, hP, hB⟩ := hfr
  have hdis : r + o.extent ≤ f ∨ f + n ≤ r := hB _ hn'
  refine ⟨fun x => if r ≤ x ∧ x < r + o.extent then rd x else rd' x,
    ⟨of, n, hof', hn', rfl, fun x hx => ?_⟩, ?_, ⟨hpos, hE, hok, ⟨fun a oa ha => ?_, hP, fun b hb => ?_⟩⟩,
    fun x hx => ?_, ho.frame fun x h1 h2 => hw' x (by omega)⟩
  · dsimp only
    split
    · rfl
    · rw [hw' x hx, hw x (by omega)]
  · cases V
    simp only [AllocView.freeObj, AllocView.addObj, AllocView.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · funext c
      simp only [LeanHeap.erase, LeanHeap.set]
      by_cases hcf : c = f
      · subst hcf; simp [Ne.symm hrf]
      · simp [hcf]
    · simp [hrf]
  · simp only [AllocView.freeObj, LeanHeap.erase] at ha
    split at ha
    · cases ha
    · exact hH a oa ha
  · exact hB b (List.mem_filter.mp hb).1
  · dsimp only
    split
    · omega
    · rfl

/-- `lean_inc` of each of `ws`, none of them `r`, after a fresh object `o`
was added at `r` is the same increments on the view without `o`,
followed by `o`'s addition: the counts written are apart from the fresh
block. -/
theorem IncEach.after_addObj {E : RuntimeEnv A} {V V₂ : AllocView} {rd rd₁ rd₂ : ByteReader}
    {r : Nat} {o : Obj} {ws : List Nat} (hV : V.WF A rd) (hfr : V.FreshBlock E o.extent r)
    (hr : V.heap r = none) (hcnt : ws.count r = 0) (hw : WritesOnly rd rd₁ r o.extent)
    (h : IncEach ws (V.addObj r o) rd₁ V₂ rd₂) :
    ∃ V₂' rdI, IncEach ws V rd V₂' rdI ∧ V₂ = V₂'.addObj r o ∧ V₂'.FreshBlock E o.extent r ∧
      WritesOnly rdI rd₂ r o.extent := by
  obtain ⟨rfl, hw₂, hrc₂⟩ := h
  obtain ⟨hpos, hE, hok, hH, hP, hB⟩ := hfr
  have hcr : ∀ c oc, V.heap c = some oc → c ≠ r := fun c oc hc e => by
    subst e; rw [hr] at hc; cases hc
  have hadd : ∀ c oc, V.heap c = some oc → (V.addObj r o).heap c = some oc := fun c oc hc => by
    simp [AllocView.addObj, LeanHeap.set, hcr c oc hc, hc]
  refine ⟨{ V with heap := fun c => (V.heap c).map fun o' =>
      (({ o'.1 with rc := incIter o'.1.rc (ws.count c) } : ObjHdr), o'.2) },
    fun x => if r ≤ x ∧ x < r + o.extent then rd x else rd₂ x,
    ⟨rfl, fun x hx => ?_, fun c oc hc hne => ?_⟩, ?_,
    ⟨hpos, hE, hok, ⟨fun a oa ha => ?_, hP, hB⟩⟩, fun x hx => ?_⟩
  · dsimp only
    split
    · rfl
    · rw [hw₂ x ?_, hw x (by omega)]
      intro c oc hc hne
      by_cases hc' : c = r
      · subst hc'
        simp only [AllocView.addObj, LeanHeap.set, ite_true, Option.some.injEq] at hc
        subst hc
        rw [hcnt] at hne
        exact absurd rfl hne
      · have hc₀ : V.heap c = some oc := by
          simpa [AllocView.addObj, LeanHeap.set, hc'] using hc
        exact hx c oc hc₀ hne
  · have hb := hrc₂ c oc (hadd c oc hc) hne
    have hlen : (rcBytes (incIter oc.1.rc (ws.count c))).length = 4 := by simp [rcBytes]
    have h8 := Obj.extent_ge (hV.1.objAt hc).2.1
    have hap := hH c oc hc
    intro i hi
    dsimp only
    split
    · omega
    · exact hb i hi
  · cases V
    simp only [AllocView.addObj, AllocView.mk.injEq, and_true]
    funext c
    by_cases hc' : c = r
    · subst hc'
      simp [LeanHeap.set, hcnt, incIter]
    · simp [LeanHeap.set, hc']
  · obtain ⟨hd, b, h0, rfl⟩ := incHeap_some ha
    have e : Obj.extent (({ hd with rc := incIter hd.rc (ws.count a) } : ObjHdr), b) =
        Obj.extent (hd, b) := Obj.extent_setRc _ _ _
    have := hH a _ h0
    omega
  · show rd₂ x = if r ≤ x ∧ x < r + o.extent then rd x else rd₂ x
    split
    · omega
    · rfl

/-- The references the closure `fix_args` builds holds: one per
occurrence of each of its fields that is not a tagged scalar. -/
theorem fixArgsObj_refs_count (fn ar : Nat) (l : List Nat) (q : Nat) :
    (fixArgsObj fn ar l).2.refs.count q = argRefs l q := by
  by_cases hq : IsScalar q
  · simp only [argRefs, hq, ite_true]
    refine List.count_eq_zero.mpr fun hm => ?_
    simp only [fixArgsObj, ObjBody.refs, ObjBody.fields, List.mem_filter] at hm
    simp [hq] at hm
  · simp only [argRefs, hq, ite_false]
    exact closure_refs_count hq

/-- **`fix_args`'s entry state** (`EntryOK` on the new closure, for
under-application): from a caller's state that is an entry state of a
call on the closure `f` and `args` (`EntryOK`), every successful
`fix_args` (apply.cpp:13-37: `lean_alloc_closure` of a fresh closure `r`
holding `f`'s fixed arguments and `args`, then the release of `f`,
exclusive, shared, persistent or multi-threaded) leads to an entry state
of a call on `r` alone, from the same frame: the arguments' references
have moved into `r`'s fields, and the fixed arguments' references are
`f`'s moved (an exclusive `f`, freed) or incremented ones (a shared `f`,
dropped). `r` is the new closure, and the shapes of what its fields
reach and of what the caller's references reach are kept.

What the new closure's fields reach is not the fresh block. The fresh
block's address must be packable (`Packable r`, the runtime's 48-bit
pointer bound): `EntryOK` asks the objects a call can drop to be at
packable addresses, and `r`, at count 1, is one, while `RuntimeEnv.Fresh`
does not bound its blocks below `2 ^ 48`. An environment whose fresh
blocks are packable gives it (`FixArgs.packable`, `ApplyInv.lean`). -/
theorem FixArgs.entryOK {E : RuntimeEnv A} {F : CallFrame} {G : Nat → Prop} {f r : Nat}
    {args : List Nat} {V V' : AllocView} {rd rd' : ByteReader} {hdr : ObjHdr} {fn ar : Nat}
    {fixed : List Nat}
    (hI : EntryOK A F G (f :: args) V rd) (hf : ¬ IsScalar f)
    (ho : V.heap f = some (hdr, .closure fn ar fixed)) (hpk : Packable r)
    (h : FixArgs E f args V rd (.ok (r, V', rd'))) :
    EntryOK A F G [r] V' rd' ∧
      V'.heap r = some (fixArgsObj fn ar (fixed ++ args)) ∧
      (∀ d, Reachable V.heap (fun q => 0 < argRefs (fixed ++ args) q) d → SameShape V.heap V'.heap d) ∧
      (∀ d, Protected F V.heap d → SameShape V.heap V'.heap d) ∧
      ∀ d, Reachable V.heap (fun q => 0 < argRefs (fixed ++ args) q) d → d ≠ r := by
  obtain ⟨hp, hrf, -⟩ := FixArgs.result_of_live ho h
  obtain ⟨hdr₁, fn₁, ar₁, fixed₁, ho₁, hfr, rd₁, hw, hob, hrel⟩ := h
  rw [ho] at ho₁; cases ho₁
  have hrefs : ∀ q, (fixArgsObj fn ar (fixed ++ args)).2.refs.count q = argRefs (fixed ++ args) q :=
    fixArgsObj_refs_count fn ar _
  generalize hodef : fixArgsObj fn ar (fixed ++ args) = o at hfr hw hob hrel hrefs ⊢
  have hrc : o.1.rc = 1 := by subst hodef; rfl
  have hcl := hI.wf.1.2.1
  have hhf : 0 < argRefs (f :: args) f := by simp [argRefs, hf]
  have hrel₀ := fun q => argRefs_release (fn := fn) (ar := ar) (fixed := fixed) hf args q
  have hsf : ∀ q, (if q = f then 1 else 0) ≤ argRefs (f :: args) q := fun q => by
    split
    · subst_vars; exact hhf
    · exact Nat.zero_le _
  -- what the new closure's fields reach is live, so not the fresh block
  have hroot : ∀ q, 0 < argRefs (fixed ++ args) q → V.heap.Live q := fun q hq => by
    by_cases hc : 0 < (ObjBody.closure fn ar fixed).refs.count q
    · exact hcl f _ ho q (List.count_pos_iff.mp hc)
    · have := hrel₀ q
      exact hI.held_live q (show 0 < argRefs (f :: args) q by omega)
  have hlive : ∀ x ∈ o.2.refs, V.heap.Live x := fun x hx =>
    hroot x (by rw [← hrefs]; exact List.count_pos_iff.mpr hx)
  have hrnone : V.heap r = none := (hI.wf.addObj hfr hw hob hlive).2
  have hnr : ∀ d, V.heap.Live d → d ≠ r := fun d hd e => by
    subst e; simp [LeanHeap.Live, hrnone] at hd
  have hreach : ∀ d, Reachable V.heap (fun q => 0 < argRefs (fixed ++ args) q) d → d ≠ r :=
    fun d hd => hnr d (hd.live hcl hroot)
  have hprot : ∀ d, Protected F V.heap d → d ≠ r := fun d hd =>
    hnr d (Protected.live (s := CallState.entry (f :: args) V rd) hI hd)
  have hshr : ∀ (W : AllocView) d, d ≠ r → SameShape V.heap W.heap d →
      SameShape V.heap (W.addObj r o).heap d := fun W d hdr hs => by
    unfold SameShape at hs ⊢
    simpa [AllocView.addObj, LeanHeap.set, hdr] using hs
  have hrs : ¬ IsScalar r := by
    obtain ⟨-, h8, -⟩ := hp
    simp only [IsScalar]; omega
  have hr1 : ∀ q, argRefs [r] q = if q = r then 1 else 0 := fun q => by
    by_cases hq : q = r
    · subst hq; simp [argRefs, hrs]
    · simp only [argRefs, hq, ite_false]
      split
      · rfl
      · simp [Ne.symm hq]
  have hnew : ∀ W : AllocView, (W.addObj r o).heap r = some o := fun W => by
    simp [AllocView.addObj, LeanHeap.set]
  obtain ⟨hdr', fn', ar', fixed', ho', hrel⟩ := hrel
  have hfa : (V.addObj r o).heap f = V.heap f := by
    simp [AllocView.addObj, LeanHeap.set, Ne.symm hrf]
  rw [hfa, ho] at ho'; cases ho'
  split at hrel
  · -- exclusive: `f`'s free, before the new closure's addition
    rename_i h1
    obtain ⟨rdW, hfree, rfl, hfrW, hwW, hobW⟩ := FreeObject.after_addObj hfr hrf hw hob hrel
    have hRel : ReleaseClosure f V rd (V.freeObj f) rdW :=
      ⟨hdr, fn, ar, fixed, ho, by simp only [h1, ↓reduceIte]; exact hfree⟩
    obtain ⟨hE₁, hsh₁⟩ := ReleaseClosure.entryOK hI hf ho hRel
    have hpr := ReleaseClosure.keeps_protected hI hf ho hRel
    have hI₂ := CallInv.addObj (held := argRefs (fixed ++ args)) hE₁ hpk hfrW hwW hobW hrc
      (fun q => Nat.le_of_eq (hrefs q))
    refine ⟨CallInv.of_held (held' := argRefs [r]) (fun q => ?_) hI₂, hnew _,
      fun d hd => hshr _ d (hreach d hd) (hsh₁ d hd), fun d hd => hshr _ d (hprot d hd) (hpr d hd),
      hreach⟩
    simp only [hrefs, hr1, Nat.sub_self, Nat.zero_add]
  · -- shared: the increments, before the new closure's addition, then `f`'s drop
    obtain ⟨V₂, rd₂, hinc, hdec⟩ := hrel
    have hcntr : (ObjBody.closure fn ar fixed).refs.count r = 0 :=
      List.count_eq_zero.mpr fun hm => hnr r (hcl f _ ho r hm) rfl
    have hV₂ := (hI.wf.addObj hfr hw hob hlive).1.incEach hinc
    obtain ⟨V₂', rdI, hincV, rfl, hfr₂, hw₂⟩ := IncEach.after_addObj hI.wf hfr hrnone hcntr hw hinc
    have hob₂ : ObjAt A rd₂ r o := hV₂.1.objAt (hnew _)
    have hI₂ := CallInv.incEach (ws := (ObjBody.closure fn ar fixed).refs) hI (fun c hc =>
      ⟨hcl f _ ho c hc, .edge (.root (.inl hhf)) ho hc⟩) hincV
    have hle : ∀ q, o.2.refs.count q ≤
        argRefs (f :: args) q + (ObjBody.closure fn ar fixed).refs.count q := fun q => by
      have := hrel₀ q; rw [hrefs]; omega
    have hI₃ := CallInv.addObj hI₂ hpk hfr₂ hw₂ hob₂ hrc hle
    have hI₄ := CallInv.of_held
      (held' := fun q => (if q = f then 1 else 0) + (if q = r then 1 else 0)) (fun q => by
        have := hrel₀ q; have := hsf q; rw [hrefs]; omega) hI₃
    have hh : 0 < (if f = f then 1 else 0) + (if f = r then 1 else 0) := by simp [Ne.symm hrf]
    have hrV : V'.heap r = some o := by
      have hno := (CallInv.exclusive (s := ⟨V₂'.addObj r o, rd₂,
        fun q => (if q = f then 1 else 0) + (if q = r then 1 else 0), [], []⟩) hI₄ (hnew _) hrc
        (by simp [hrf])).2.2
      exact (DecRef.keeps hdec hrf hno).trans (hnew _)
    have hI₅ := (CallStep.inv_drop (s := ⟨V₂'.addObj r o, rd₂,
      fun q => (if q = f then 1 else 0) + (if q = r then 1 else 0), [], []⟩) hI₄ hh hdec).1
    have hs₂ : ∀ c, c ≠ r → SameShape V.heap (V₂'.addObj r o).heap c := fun c hc =>
      hshr _ c hc (IncEach.sameShape hincV c)
    refine ⟨CallInv.of_held (held' := argRefs [r]) (fun q => ?_) hI₅, hrV, fun d hd => ?_,
      fun d hd => ?_, hreach⟩
    · simp only [hr1]
      split <;> split <;> omega
    · refine (hs₂ d (hreach d hd)).trans (CallInv.drop_keeps hI₄ hh hdec d ?_)
      have hd₂ := Reachable.of_shape (fun c hc => hs₂ c (hreach c hc)) hd
      refine hd₂.lift (P := Reachable _ _) (fun q hq => .edge (.root ?_) (hnew _) ?_)
        fun a oa b ha hb ih => .edge ih ha hb
      · show single f r < (if r = f then 1 else 0) + (if r = r then 1 else 0)
        simp [single, hrf]
      · exact List.count_pos_iff.mp (by rw [hrefs]; exact hq)
    · refine (hs₂ d (hprot d hd)).trans (CallInv.drop_keeps_frame hI₄ hh hdec d ?_)
      refine (Reachable.of_shape (fun c hc => hs₂ c (hprot c hc)) hd).mono_roots
        fun q (hq : 0 < F.ext q) => ?_
      show single f q < F.ext q + ((if q = f then 1 else 0) + (if q = r then 1 else 0))
      simp only [single]
      split <;> omega

/-- **Under-application from a caller's entry state, at any arity, with
heap arguments**: `lean_apply_n(f, ws)` (at any fuel of the model's
`ApplyAux`; `Apply` is one) on a closure missing more than `ws.length`
arguments, `ts₁ ++ ts₂` with `ts₂` nonempty, representing `g` uncurried
(`IsFunN`, at any count, multi-threaded and persistent included, its
captures heap objects or tagged scalars), with `ws` representing the
arguments `xs` in every heap keeping the shapes of what they reach,
from a caller's entry state on `f` and `ws`, returns a fresh closure
representing `g` applied to `xs` (`IsFunN` at `ts₂`) in the heap after
`f`'s release, from an entry state on it alone, from the caller's frame
(`FixArgs.entryOK`). Its capture invariant is the old one with the shapes
of what `ws` reach (so the arguments' representation holds wherever it
does), and the environment's invariant and what the caller's frame
reaches are kept. The new closure's address must be packable
(`Packable r`; `FixArgs.packable` gives it from `RuntimeEnv.Packable`).
The arguments' widths need not be given: the new closure holds them, as
a well-formed object. `ts₁ = []` is allowed, an application to no
arguments, which the model's `ApplyAux` has (a copy of the closure)
though the runtime never makes it (`Apply` asks for an argument). -/
theorem applyUnderN {ts₁ ts₂ : List ReprTy} {δ : Type} [LeanRepr δ] {S : CodeSpecs}
    {E : RuntimeEnv A} {Γ : GlobalEnv} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f r fuel : Nat} {ws : List Nat} {g : ReprTy.Fun ts₁ (ReprTy.Fun ts₂ δ)} {xs : ReprTy.Args ts₁}
    (hf : IsFunN E S Γ (ts₁ ++ ts₂) V.heap f (ReprTy.Fun.uncurry g))
    (hx : ReprTy.ArgsDom ts₁ xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ ws, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts₁ xs ws)
    (h₂ : ts₂ ≠ []) (hentry : EntryOK A F Γ.roots (f :: ws) V rd) (hΓ : Γ.inv V.heap)
    (hpk : Packable r) (h : ApplyAux S E (fuel + 1) f ws V rd (.ok (r, V', rd'))) :
    IsFunN E S Γ ts₂ V'.heap r (g.app xs) ∧ EntryOK A F Γ.roots [r] V' rd' ∧ Γ.inv V'.heap ∧
      ∀ d, Protected F V.heap d → SameShape V.heap V'.heap d := by
  have hp := hf.1
  obtain ⟨-, -, hdr, fn, fixed, spec, Cap, -, ho, -, hs, -, hloc, hcap, hacc, -, hcomp⟩ := hf
  have hpf := hp.not_isScalar
  have hlen : ws.length = ts₁.length := (ha V.heap fun _ _ => rfl).length
  have h₂l : 0 < ts₂.length := List.length_pos_iff.mpr h₂
  have h := (applyAux_closure ho hpf).mp h
  have hcase : applyCase fixed.length (fixed.length + (ts₁ ++ ts₂).length) ws.length = .under := by
    simp only [applyCase, List.length_append]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  rw [hcase] at h
  obtain ⟨hrp, -, -⟩ := FixArgs.result_of_live ho h
  obtain ⟨hE', ho', hsh, hpr, hne⟩ := FixArgs.entryOK hentry hpf ho hpk h
  have ha' : ∀ w ∈ ws, w < addrSpace := fun w hw =>
    (hE'.wf.1.objAt ho').2.1.2.2.2.2.2.1 w (by simp [ObjBody.fields, hw])
  have hΓ' : Γ.inv V'.heap :=
    Γ.inv_local _ _ (fun d hd => hpr d (hd.mono_roots fun q hq => hentry.globals q hq)) hΓ
  have hfp : ∀ c ∈ fixed ++ ws, ∀ d, Footprint V.heap c d →
      Reachable V.heap (fun q => 0 < argRefs (fixed ++ ws) q) d := fun c hc d hd =>
    hd.mono_roots fun q ⟨hq, hns⟩ => argRefs_pos (hq ▸ hc) hns
  have hloc' : CapturesLocal (fixed ++ ws)
      (fun H => Cap H ∧ ∀ d, (∃ c ∈ ws, Footprint V.heap c d) → SameShape V.heap H d) := by
    rintro H H' hHH ⟨hc, hw⟩
    refine ⟨hloc H H' (fun d ⟨c, hc, hd⟩ => hHH d ⟨c, List.mem_append_left _ hc, hd⟩) hc,
      fun d ⟨c, hcw, hd⟩ => (hw d ⟨c, hcw, hd⟩).trans (hHH d ⟨c, List.mem_append_right _ hcw, ?_⟩)⟩
    exact Reachable.of_shape (fun e he => hw e ⟨c, hcw, he⟩) hd
  have hr : r ∉ fixed ++ ws := fun hm => hne r (.root (argRefs_pos hm hrp.not_isScalar)) rfl
  have har : fixed.length + (ts₁ ++ ts₂).length = (fixed ++ ws).length + ts₂.length := by
    simp only [List.length_append]; omega
  rw [har] at ho'
  refine ⟨⟨hrp, h₂, ⟨1, objectCsSz, 0, Layout.tagClosure⟩, fn, fixed ++ ws, spec, _,
    ⟨F, [r], V', rd', hE', hΓ', fun _ _ => rfl⟩, ho', rfl, hs, hr, hloc',
    ⟨hloc _ _ (fun d ⟨c, hc, hd⟩ => hsh d (hfp c (List.mem_append_left _ hc) d hd)) hcap,
      fun d ⟨c, hc, hd⟩ => hsh d (hfp c (List.mem_append_right _ hc) d hd)⟩,
    ⟨fun c hc => ?_, hacc.2.1, fun ys vs W rdW F₀ hy hb hw hc' hΓW hEW => ?_⟩,
    ⟨V', rd', hE'.wf, rfl, fun _ _ => rfl⟩, ?_⟩, hE', hΓ', hpr⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact hacc.1 c hc
    · exact ha' c hc
  · rw [List.append_assoc] at hw hEW ⊢
    exact hacc.2.2 (xs.append ys) (ws ++ vs) W rdW F₀ (hx.append hy) ((ha _ hc'.2).append hb) hw hc'.1
      hΓW hEW
  · intro ys vs W rdW r' W' rdW' hy hb hc' hΓW hpost
    rw [List.append_assoc] at hpost
    have := hcomp (xs.append ys) (ws ++ vs) W rdW r' W' rdW' (hx.append hy) ((ha _ hc'.2).append hb)
      hc'.1 hΓW hpost
    rwa [ReprTy.Fun.app_uncurry] at this

/-- **The under-application's new closure stays callable** (a binding's
callability kept): in `applyUnderN`'s setting, if the closure `f` was inheritable on
`D` in the caller's heap (`CallableOnN.Inheritable`), the fresh closure
`r` holding its fixed arguments and `ws` is `CallableOnN`, and
inheritable again, at its reduced arity `ts₂`, in the
heap after `f`'s release, on the tuples `ys` with `xs` followed by `ys`
in `D` that have a compatible entry of `r`'s code (`CallableOnN.restrict`:
`fix_args` keeps the shapes of what the fixed arguments and `ws` reach,
and `ws`'s representation is local to them). -/
theorem applyUnderN_callable {ts₁ ts₂ : List ReprTy} {δ : Type} [LeanRepr δ] {S : CodeSpecs}
    {E : RuntimeEnv A} {Γ : GlobalEnv} {F : CallFrame} {V V' : AllocView} {rd rd' : ByteReader}
    {f r fuel : Nat} {ws : List Nat} {g : ReprTy.Fun ts₁ (ReprTy.Fun ts₂ δ)} {xs : ReprTy.Args ts₁}
    {D : ReprTy.Args (ts₁ ++ ts₂) → Prop}
    (hf : IsFunN E S Γ (ts₁ ++ ts₂) V.heap f (ReprTy.Fun.uncurry g))
    (hc : CallableOnN.Inheritable A S Γ (ts₁ ++ ts₂) V.heap f D) (hx : ReprTy.ArgsDom ts₁ xs)
    (ha : ∀ H, (∀ d, (∃ c ∈ ws, Footprint V.heap c d) → SameShape V.heap H d) →
      ReprTy.ArgsBoxed H ts₁ xs ws)
    (h₂ : ts₂ ≠ []) (hentry : EntryOK A F Γ.roots (f :: ws) V rd)
    (hpk : Packable r) (h : ApplyAux S E (fuel + 1) f ws V rd (.ok (r, V', rd'))) :
    ∃ (hdr : ObjHdr) (fn : Nat) (fixed : List Nat),
      V.heap f = some (hdr, .closure fn (fixed.length + (ts₁ ++ ts₂).length) fixed) ∧
      CallableOnN A S Γ ts₂ V'.heap r (fun ys =>
        D (xs.append ys) ∧ ∃ vs W rdW F₀, CallEntry A Γ ts₂ V'.heap (fixed ++ ws) ys vs W rdW F₀) ∧
      CallableOnN.Inheritable A S Γ ts₂ V'.heap r fun ys =>
        D (xs.append ys) ∧ ∃ vs W rdW F₀, CallEntry A Γ ts₂ V'.heap (fixed ++ ws) ys vs W rdW F₀ := by
  have hp := hf.1
  obtain ⟨-, -, hdr, fn, fixed, spec, Cap, -, ho, -, hs, -, -, -, -, -, -⟩ := hf
  have hpf := hp.not_isScalar
  have hlen : ws.length = ts₁.length := (ha V.heap fun _ _ => rfl).length
  have h₂l : 0 < ts₂.length := List.length_pos_iff.mpr h₂
  have h := (applyAux_closure ho hpf).mp h
  have hcase : applyCase fixed.length (fixed.length + (ts₁ ++ ts₂).length) ws.length = .under := by
    simp only [applyCase, List.length_append]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  rw [hcase] at h
  obtain ⟨-, ho', hsh, -, -⟩ := FixArgs.entryOK hentry hpf ho hpk h
  have hfp : ∀ c ∈ fixed ++ ws, ∀ d, Footprint V.heap c d →
      Reachable V.heap (fun q => 0 < argRefs (fixed ++ ws) q) d := fun c hc d hd =>
    hd.mono_roots fun q ⟨hq, hns⟩ => argRefs_pos (hq ▸ hc) hns
  refine ⟨hdr, fn, fixed, ho, CallableOnN.restrict hc ho ho'
    (fun d ⟨c, hc, hd⟩ => hsh d (hfp c (List.mem_append_left _ hc) d hd)) h₂ hx
    (fun H hH => ha H fun d ⟨c, hc, hd⟩ => ?_)⟩
  have hV : ∀ e, Footprint V.heap c e → SameShape V.heap V'.heap e := fun e he =>
    hsh e (hfp c (List.mem_append_right _ hc) e he)
  exact (hV d hd).trans (hH d ⟨c, hc, Footprint.sameShape_mono hV hd⟩)

end LeanObjectModel
