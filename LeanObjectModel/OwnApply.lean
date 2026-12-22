/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanObjectModel.OwnNest

/-!
# Applications through a closure as one caller run (milestone 5)

`OwnNest.lean` nests a code's run in its caller's for one application
(`ReleaseClosure.nestRun`, `OverCall.nestRun`), the code's run a
hypothesis about any run from the code's entry. Here:

- what a run keeps of what its frame holds (`GRun.frameBody`: an object
  the caller's frame holds is there at the end, its body unchanged), so
  the closure an over-application drops after its code returns is still
  that closure (`OverCall.composeRun`), and the parts of that drop's
  domain decided at the code's entry are derived there: the closure and
  its fixed arguments are no single-threaded protected objects at the
  end when they are none at entry (a count at most 0 stays so under
  `Rely`, `Rely.pos_back`), leaving, at the code's end, the conditions
  on what the drop can exhaust beyond the closure (`ResumeDropOK`);
- the code's run tied to its contract (`CodeRunsAt`): from each state
  the application reaches at which the code is called, each successful
  outcome of the code's `spec.Post` is the end of a run of the callee's
  frame from its entry, ending at the outcome's view and bytes and
  holding the reference to its result;
- `lean_apply_n` as one caller run (`ApplyAux.nestRun`): the scalar
  arm's drops (`DecEach.ownRun`), `fix_args` (`FixArgs.ownRun`), the
  saturated call (`ReleaseClosure.nestRun`, then the code's run) and
  the over-application (`OverCall.composeRun`, the code's run,
  `OverReturn`, then the application of the result to the rest,
  recursively), under the domains each phase asks at the states the
  application reaches (`ApplyDom`, recursive as `ApplyAux` is).
-/

@[expose] public section

namespace LeanObjectModel

variable {A : AddrProfile}

/-! ## What a run keeps of what the frame holds -/

/-- An object the caller's frame holds survives a step of the call, its
body unchanged: it stays held (`Discipline.held_ge` after the step), so
live, and a primitive changes only counts of what survives it
(`RCMove`). -/
theorem OwnStep.frameBody {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OwnStep A Q hf c p s s') (hd : Discipline Q hf s) {x : Nat} (hx : 1 ≤ hf x) {o : Obj}
    (ho : s.g.V.heap x = some o) : ∃ o', s'.g.V.heap x = some o' ∧ o'.2 = o.2 := by
  obtain ⟨-, hd', hinv'⟩ := h.discipline hd
  obtain ⟨-, o', ho'⟩ := hinv'.1.held_live (a := x) (by have := hd'.held_ge x; omega)
  obtain ⟨_, hmv⟩ := (h.facts hd.inv).move
  exact ⟨o', ho', by rw [(hmv.2.2 x o o' ho ho').1]⟩

/-- An object the caller's frame holds survives another thread's step,
its body unchanged (`OtherStep.frame`: the bodies of what the caller
retains are kept). -/
theorem OtherStep.frameBody {Q : Nat → Prop} {hf c p : Nat → Nat} {s s' : RunState}
    (h : OtherStep A Q hf c p s s') (hd : Discipline Q hf s) {x : Nat} (hx : 1 ≤ hf x) {o : Obj}
    (ho : s.g.V.heap x = some o) : ∃ o', s'.g.V.heap x = some o' ∧ o'.2 = o.2 := by
  obtain ⟨-, hd', hinv'⟩ := h.discipline hd
  obtain ⟨-, o', ho'⟩ := hinv'.1.held_live (a := x) (by have := hd'.held_ge x; omega)
  exact ⟨o', ho', (h.frame hd).2.2 x o o' (.root hx) ho ho'⟩

/-- **An object the caller's frame holds is kept through a call's run**:
there at the end, its body the same. -/
theorem GRun.frameBody {Q : Nat → Prop} {hf c p : Nat → Nat} {s t : RunState}
    (h : GRun (OwnStep A Q hf) (OtherStep A Q hf) c p s t) (hd : Discipline Q hf s) {x : Nat}
    (hx : 1 ≤ hf x) {o : Obj} (ho : s.g.V.heap x = some o) :
    ∃ o', t.g.V.heap x = some o' ∧ o'.2 = o.2 := by
  induction h generalizing o with
  | done => exact ⟨o, ho, rfl⟩
  | own hs _ ih =>
    obtain ⟨o₁, ho₁, e₁⟩ := hs.frameBody hd hx ho
    obtain ⟨o', ho', e'⟩ := ih (hs.discipline hd).2.1 ho₁
    exact ⟨o', ho', e'.trans e₁⟩
  | env hs _ ih =>
    obtain ⟨o₁, ho₁, e₁⟩ := hs.frameBody hd hx ho
    obtain ⟨o', ho', e'⟩ := ih (hs.discipline hd).2.1 ho₁
    exact ⟨o', ho', e'.trans e₁⟩

/-- Under `Rely`, a protected object with a positive count after it had
the same positive count before it: a count below 0 stays below 0, any
other is unchanged (`RelyCount`). -/
theorem Rely.pos_back {Q : Nat → Prop} {held : Nat → Nat} {H H' : LeanHeap}
    (h : Rely Q held H H') {x : Nat} (hq : Q x) {o' : Obj} (ho' : H' x = some o')
    (hpos : 0 < o'.1.rc) : ∃ o, H x = some o ∧ 0 < o.1.rc := by
  obtain ⟨hsh, hc⟩ := h x hq
  cases hx : H x with
  | none => unfold SameShape at hsh; rw [hx, ho'] at hsh; cases hsh
  | some o =>
    refine ⟨o, rfl, ?_⟩
    have := (hc o o' hx ho').2
    unfold RelyCount at this
    split at this
    · omega
    · omega

/-! ## The over-application, its resumed drop's entry-decided domain derived -/

/-- What the drop of the closure `f` after its code returns asks at the
code's end (`g`) that its entry does not decide: no ledger entry about
what the drop can exhaust is without a source; what it can exhaust is
allocator-backed and, beyond `f`, packable and not a task; and what an
object beyond `f` it can exhaust refers to is no single-threaded
protected object. (For `f` itself, and what it refers to, its fixed
arguments, these follow from the entry: `OverCall.composeRun`.) -/
def ResumeDropOK (Q : Nat → Prop) (g : GState) (f : Nat) : Prop :=
  (∀ x ∈ g.L, ∀ c, DropExhausts g.V.heap f c → x.target = c → x.src.isSome) ∧
  (∀ c, DropExhausts g.V.heap f c → ∀ oc, g.V.heap c = some oc →
    AllocBacked g.V c oc ∧ (c ≠ f → Packable c ∧ ∀ size fs, oc.2 ≠ .sealed .task size fs)) ∧
  ∀ b ob, b ≠ f → DropExhausts g.V.heap f b → g.V.heap b = some ob →
    ∀ x ∈ ob.2.refs, ∀ ox, Q x → g.V.heap x = some ox → ox.1.rc ≤ 0

/-- **The over-application's phases as one caller run, the resumed
drop's entry-decided domain derived** (`OverCall.nestRun`, its `hret`
narrowed to `ResumeDropOK`): when `apply_oversat` drops a shared `f`
after the call, `f` is still the closure it was (the caller kept its
reference over the call, so the callee's frame holds it,
`GRun.frameBody`), so not a task, and what it refers to is its fixed
arguments; it and they are no single-threaded protected objects at the
code's end when they are none at entry (`hQf'`, and `hws`), a count at
most 0 staying so under `Rely` (`GRun.call`, `Rely.pos_back`). -/
theorem OverCall.composeRun {Q : Nat → Prop} {hf : Nat → Nat} (s : RunState) {rf : Bool} {f : Nat}
    {hdr : ObjHdr} {fn ar : Nat} {fixed args : List Nat} {k n : Nat} {V₀ : AllocView}
    {rd₀ : ByteReader}
    (h : OverCall rf f hdr fn ar fixed n s.g.V s.g.rd V₀ rd₀)
    (ho : s.g.V.heap f = some (hdr, .closure fn ar fixed))
    (hd : Discipline Q hf s) (hl : s.Laid A hf) (ht : s.g.TokensOK)
    (hargs : ∀ q, argRefs args q + single f q ≤ s.mine q)
    (hcom : ∀ q, Q q → hf q = 0 →
      0 < s.mine q - (if rf = true ∨ hdr.rc = 1 then single f q else 0) - argRefs (args.take k) q →
      s.mine q + s.g.L.count (.incPending q) ≤ s.g.held q)
    (hQf : hdr.rc = 1 → ¬ Q f)
    (hex : hdr.rc = 1 → StaleOnly s.g.L f ∧
      (rf = true → AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hws : hdr.rc ≠ 1 → ∀ w ∈ (ObjBody.closure fn ar fixed).refs,
      Q w → ∀ ow, s.g.V.heap w = some ow → ow.1.rc ≤ 0)
    (hdrop : rf = true → hdr.rc ≠ 1 → (Q f → hdr.rc ≤ 0) ∧
      (DropExhausts (s.g.V.heap.incEach (ObjBody.closure fn ar fixed).refs) f f →
        (∀ x ∈ s.g.L, x.target = f → x.src.isSome) ∧
          AllocBacked s.g.V f (hdr, .closure fn ar fixed)))
    (hQf' : rf = false → hdr.rc ≠ 1 → Q f → hdr.rc ≤ 0) :
    ∃ s₁ : RunState, s₁.g.V = V₀ ∧ s₁.g.rd = rd₀ ∧
      s₁.mine = (fun q => s.mine q + argRefs fixed q -
        (if rf = true ∨ hdr.rc = 1 then single f q else 0)) ∧
      s₁.hfTok = s.hfTok ∧ (rf = false → hdr.rc = 1 → s₁.mineTok (f, n)) ∧
      Discipline Q hf s₁ ∧ s₁.Laid A hf ∧ s₁.g.TokensOK ∧
      GRun (OwnStep A Q hf) (OtherStep A Q hf)
        (fun q => if rf = true ∨ hdr.rc = 1 then single f q else 0) (argRefs fixed) s s₁ ∧
      Discipline Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))
        (s₁.callee (argRefs (fixed ++ args.take k))) ∧
      (s₁.callee (argRefs (fixed ++ args.take k))).Laid A
        (s₁.calleeHf hf (argRefs (fixed ++ args.take k))) ∧
      ∀ {c p : Nat → Nat} {t : RunState} {V₃ : AllocView} {rd₃ : ByteReader},
        GRun (OwnStep A Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k))))
          (OtherStep A Q (s₁.calleeHf hf (argRefs (fixed ++ args.take k)))) c p
          (s₁.callee (argRefs (fixed ++ args.take k))) t →
        OverReturn rf f hdr n rd₀ t.g.V t.g.rd V₃ rd₃ →
        (rf = false → hdr.rc ≠ 1 → ResumeDropOK Q t.g f) →
        ∃ σ₃ : RunState, σ₃.g.V = V₃ ∧ σ₃.g.rd = rd₃ ∧ σ₃.hfTok = s.hfTok ∧
          σ₃.mine = (fun q => (s₁.resume (argRefs (fixed ++ args.take k)) t).mine q -
            (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0)) ∧
          GRun (OwnStep A Q hf) (OtherStep A Q hf)
            (fun q => (if rf = true ∨ hdr.rc = 1 then single f q else 0) + c q +
              (if rf = false ∧ hdr.rc ≠ 1 then single f q else 0))
            (fun q => argRefs fixed q + p q) s σ₃ := by
  obtain ⟨s₁, hV, hrd, hmine, hhfT, hmt, hd₁, hl₁, ht₁, hr₁, hdc, hlc, hk⟩ :=
    OverCall.nestRun (A := A) s h ho hd hl ht hargs hcom hQf hex hws hdrop
  refine ⟨s₁, hV, hrd, hmine, hhfT, hmt, hd₁, hl₁, ht₁, hr₁, hdc, hlc,
    fun {c p t V₃ rd₃} hcal hret hdom => hk hcal hret fun h0 h1 => ?_⟩
  obtain ⟨hL, hfr, hch⟩ := hdom h0 h1
  let a := argRefs (fixed ++ args.take k)
  -- `f` at the code's entry: the fixed arguments incremented, the body kept
  have hinc : IncEach (ObjBody.closure fn ar fixed).refs s.g.V s.g.rd V₀ rd₀ := by
    simpa [OverCall, h0, h1] using h
  have ho₁ : ∃ h₁ : ObjHdr, s₁.g.V.heap f = some (h₁, .closure fn ar fixed) := by
    rw [hV, hinc.1]; simp [ho]
  -- the callee's frame holds the reference the caller kept to `f`
  have hframe : 1 ≤ s₁.calleeHf hf a f := by
    have e : (if rf = true ∨ hdr.rc = 1 then single f f else 0) = 0 := by simp [h0, h1]
    have := hargs f; have := argRefs_take_le args k f
    simp only [RunState.calleeHf, a, hmine, e]; rw [argRefs_append]
    simp only [single_self] at *; omega
  obtain ⟨h₁, ho₁⟩ := ho₁
  obtain ⟨of, hof, eof⟩ := GRun.frameBody hcal hdc hframe ho₁
  simp only at eof
  -- counts at most 0 at entry stay so
  have hR₁ := (hr₁.call hd).2.2.2.2
  have hR₂ := (hcal.call hdc).2.2.2.2
  have hback : ∀ x ox, Q x → t.g.V.heap x = some ox → 0 < ox.1.rc →
      ∃ o, s.g.V.heap x = some o ∧ 0 < o.1.rc := fun x ox hq hx hpos => by
    obtain ⟨o₁, ho₁', hp₁⟩ := hR₂.pos_back hq hx hpos
    exact hR₁.pos_back hq ho₁' hp₁
  refine ⟨hL, fun c hc oc hoc => ?_, fun x ox hq hx hpos => ?_⟩
  · obtain ⟨hb, hpk⟩ := hfr c hc oc hoc
    refine ⟨hb, fun hcf => (hpk hcf).1, fun size fs => ?_⟩
    by_cases e : c = f
    · subst e; rw [hof] at hoc; cases hoc; rw [eof]; intro h; cases h
    · exact (hpk e).2 size fs
  · obtain ⟨o, hox, hpos₀⟩ := hback x ox hq hx hpos
    rintro (e | ⟨b, ob, hb, hob, hm⟩)
    · subst e; rw [ho] at hox; cases hox; have := hQf' h0 h1 hq; simp only at hpos₀; omega
    · by_cases e : b = f
      · subst e; rw [hof] at hob; cases hob; rw [eof] at hm
        have := hws h1 x hm hq o hox; omega
      · have := hch b ob e hb hob x hm ox hq hx; omega

end LeanObjectModel
