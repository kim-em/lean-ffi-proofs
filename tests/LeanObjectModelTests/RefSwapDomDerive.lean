/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModel
import LeanObjectModelTests.CallLift
import LeanObjectModelTests.GetWindow
import LeanObjectModelTests.ApplyRefSet
import LeanObjectModelTests.ApplyRefSetST

/-!
# A ref exchange's domain derived: its residuals needed, its derivation used

`RefSwapEffect.refSwapDom` derives `RefSwapDom` from the contract's
exchange and the discipline, keeping four residual premises, restated
here as `RSelf`, `RPut`, `RKeep` and `RUpd` (each passed to the theorem,
so a change to its text there fails here). Each residual is needed: at
a state meeting every other premise of the theorem (`*_prem`) and the
other three residuals (`*_others`), `RefSwapDom` fails (`*_needed`), so
the residual fails there (`*_fails`). The retention counterexamples
are on a nested call's stack: each suspended level's frame is within the
active one (`keep_frames`, `upd_frames`, `RetPolicy.FramesBelow`) and
its protected object the active one's (`keep_nest`, `upd_nest`), in the
discipline at that frame (`CallLift.disc_gen`), and their residuals'
gates hold there (`keep_noAvoid`, `upd_gates`: no path from another of
the frame's roots avoids the ref, and the store's ref is not
exclusive; `keep_noNew`, `upd_noNew`: none re-enters through the
ref's new slot):

* `keep_fails` (`hkeep`): the take of the only stable slot by which a
  suspended level retains a multi-threaded object;
* `put_fails` (`hput`): `GetWindow.lean`'s put into the slot an open get
  window has emptied;
* `self_fails` (`hself`): the store of a single-threaded ref the call
  holds once into its own slot;
* `upd_fails` (`hupd`): the store over the only stable slot by which a
  level whose frame does not hold the ref retains a multi-threaded
  object, the ref not exclusive.

And the derivation is used, its four residuals discharged
(`*_resid`): `atomic_derived` and `st_derived` re-derive
`ApplyRefSet.rSwapDom` and `ApplyRefSetST.rSwapDom`'s domains (the
closure and lender parts from the theorem, with no premise on the
operations in flight; the store's authority from the call's
reference), and `borrow_derived` derives the authority of a store into
a ref the call reaches only through an owning field of an object it
holds, by the theorem's edge case.

The derivation does work at states where each of the four residuals
holds with its content, its guards proved (`*P_guards`, `put_guards2`):
`selfP_dom`,
a single-threaded ref stored into its own slot, the store's authority an
owning edge from another object the call reaches (`selfP_edge`,
`selfP_auth`); `put_dom2`, a put beside another thread's open get window, whose
window check is computed over the operations in flight
(`put_content2`); `keepP_dom` and `updP_dom`, a take and a store over the
slot by which a suspended level retains its object through the ref,
the object kept by another of the frame's roots (`keepP_retained`,
`updP_retained`, not through the ref: `keepP_notViaG`, `updP_notViaP`).
`hkeep` and `hupd` say that no protected object sits in their
configuration, where the object is retained after the change by no
stable path (`StableReach.keep_guards_excl`,
`RefSwapEffect.upd_guards_excl`; at the counterexamples `keep_excl`,
`upd_excl`).
The residuals are exact (proved: `residuals_of_refSwapDom`): under the
theorem's other premises their conjunction is `RefSwapDom`
(`residuals_iff`, by `RefSwapEffect.refSwapDom_iff`).
-/

namespace LeanObjectModelTests.RefSwapDomDerive

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLift (disc_of disc_gen single_heap argRefs_le argRefs_ne)

private abbrev A : AddrProfile := .aarch64_va48

/-! ## The objects and states -/

/-- A ref at `r` holding `x`. -/
def refO (r : Int) (x : Nat) : Obj := (⟨r, 16, 0, OpaqueKind.ref.tag⟩, .sealed .ref 16 [x])

/-- A constructor with no field at `r`. -/
def cO (r : Int) : Obj := (⟨r, 8, 0, 0⟩, .ctor [] [])

/-- A constructor at `1` with the one field `x`. -/
def pO (x : Nat) : Obj := (⟨1, 16, 1, 0⟩, .ctor [x] [])

/-- A state with no deletion, marking, token, ledger entry or operation
in flight, the call holding `0x40` once, its caller's frame nothing. -/
def mkσ (V : AllocView) (rd : ByteReader) (held : Nat → Nat) : RunState :=
  ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, argRefs [0x40], fun _ => False, fun _ => False, none⟩

theorem mkσ_at (V : AllocView) (rd : ByteReader) (held : Nat → Nat) :
    (mkσ V rd held).At (CallState.entry [0x40] V rd) :=
  ⟨rfl, rfl, rfl, fun _ => by simp [mkσ, CallState.entry], (fun _ h => nomatch h), (fun _ h => nomatch h),
    List.nodup_nil⟩

/-- An object pinned by its heap entry. -/
theorem pin {H : LeanHeap} {x : Nat} {o₀ o : Obj} (h0 : H x = some o₀) (ho : H x = some o) : o = o₀ := by
  rw [h0] at ho; cases ho; rfl

/-- The call's reference to `0x40` and a frame holding at most `0x40`
once, within `0x40` held twice. -/
theorem le_held2 {hf : Nat → Nat} (h40 : hf 0x40 ≤ 1) (hne : ∀ q, q ≠ 0x40 → hf q = 0) (q : Nat) :
    argRefs [0x40] q + hf q ≤ heldOf [(0x40, 2)] q := by
  by_cases e : q = 0x40
  · subst e; have : argRefs [0x40] 0x40 = 1 := by decide
    rw [this]; simp [heldOf]; omega
  · rw [argRefs_ne e, hne q e]; exact Nat.zero_le _

/-- **The premises of `RefSwapEffect.refSwapDom` besides its residuals**:
the contract's exchange, the run state at its call state, the
discipline, the call idle, its globals rooted. -/
abbrev RPrem (Q Pw : Nat → Prop) (hf : Nat → Nat) (G : Nat → Prop) (k : RefOp) (s : CallState)
    (σ : RunState) (x : Nat) (t : CallState) : Prop :=
  RefSwapEffect A G k s x t ∧ σ.At s ∧ DisciplineP Q Pw hf σ ∧ σ.g.CallIdle ∧
    ∀ g, G g → 0 < hf g ∨ (∃ o, s.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ σ.g.D

/-! ## The residuals, as `RefSwapEffect.refSwapDom` states them

Each is passed to the theorem below, so a change to its text there
fails here. -/

/-- `hself`. -/
abbrev RSelf (hf : Nat → Nat) (s : CallState) (σ : RunState) (x : Nat) (t : CallState) : Prop :=
  ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) → 0 < o.1.rc →
    0 < b.refs.count x → s.held x ≤ b.refs.count x → hf x = 0 →
      ∃ z, z ≠ x ∧ CallAccessible hf σ z ∧ σ.g.OwnsEdge z x

/-- `hput`. -/
abbrev RPut (Q Pw : Nat → Prop) (σ : RunState) (k : RefOp) (x : Nat) : Prop :=
  ∀ o, σ.g.V.heap x = some o → o.1.rc ≤ 0 → isUnshared o.1.rc = false →
    (Q x → Pw x) → k = .put → ∀ op ∈ σ.g.pend, op.getWord? x = none

/-- `hkeep`. -/
abbrev RKeep (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (σ : RunState) (k : RefOp) (x : Nat)
    (t : CallState) : Prop :=
  ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
    o.1.rc ≤ 0 → k ≠ .put →
    ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → ∀ a oa,
      P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
      StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
      ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
      ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
      ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a

/-- `hupd`. -/
abbrev RUpd (Ψ : RetPolicy) (Q : Nat → Prop) (hf : Nat → Nat) (σ : RunState) (x : Nat)
    (t : CallState) : Prop :=
  ∀ o b, σ.g.V.heap x = some o → t.view.heap x = some (o.1, b) →
    0 < o.1.rc →
    ¬ (hf x = 0 ∧ ∀ z oz, σ.g.V.heap z = some oz →
      oz.2.stable.refs.count x ≤ σ.g.L.count (.stale z x)) →
    ∀ P R, (P, R) ∈ ((Q, hf) :: Ψ) → R x ≤ hf x → ∀ a oa,
      P a → σ.g.V.heap a = some oa → oa.1.rc < 0 →
      StableReach R σ.g a → R a = 0 → StableReach R σ.g x →
      ¬ OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (fun r => 1 ≤ R r ∧ r ≠ x) a →
      ¬ (∃ y, y ≠ x ∧ σ.g.L.count (.stale x y) < b.refs.count y ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = y) a) →
      ¬ ∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a

/-- **The restated residuals are the theorem's, both ways**: what
`RefSwapEffect.refSwapDom` asks (above, `RPrem` and the four) gives
`RefSwapDom`, and `RefSwapDom` gives the four back: the residuals are
exact (proved: `RefSwapEffect.residuals_of_refSwapDom`). -/
theorem residuals_iff {Ψ : RetPolicy} {Pw Q G : Nat → Prop} {hf : Nat → Nat} {σ : RunState} {k : RefOp}
    {s t : CallState} {x : Nat} (hp : RPrem Q Pw hf G k s σ x t) :
    (RSelf hf s σ x t ∧ RPut Q Pw σ k x ∧ RKeep Ψ Q hf σ k x t ∧ RUpd Ψ Q hf σ x t) ↔
      RefSwapDom Ψ Q hf s.held σ k x t :=
  hp.1.refSwapDom_iff hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2

/-- What is reached by owning edges stays in `S`, when the roots are in
it and its edges lead into it. -/
theorem reach_within {H : LeanHeap} {L : List InFlight} {P roots S : Nat → Prop}
    (hr : ∀ c, roots c → S c)
    (he : ∀ y c o, S y → H y = some o → L.count (.stale y c) < o.2.refs.count c → P c → S c) {c : Nat}
    (h : OwnedReach H L P roots c) : S c := by
  induction h with
  | root h => exact hr _ h
  | @edge y c o _ ho hlt hp ih => exact he y c o ih ho hlt hp

/-- With no root, nothing is reached. -/
theorem not_reach_of_no_root {H : LeanHeap} {L : List InFlight} {P roots : Nat → Prop}
    (hr : ∀ c, ¬ roots c) {c : Nat} : ¬ OwnedReach H L P roots c := fun h => by
  induction h with
  | root h => exact hr _ h
  | edge _ _ _ _ ih => exact ih

theorem refs_null : (ObjBody.sealed .ref 16 [0]).refs = [] := by decide

theorem refs_3 : (ObjBody.sealed .ref 16 [3]).refs = [] := by decide

theorem writes16 (rd : ByteReader) (x : Nat) (o o' : Obj) (h : o.encode.length = 16)
    (h' : o'.extent = 16) : WritesOnly rd (writeBytes rd x o.encode) x o'.extent := fun z hz =>
  writeBytes_writesOnly rd x _ z (by omega)

/-! ## `hkeep`: a suspended level's retention across a take -/

/-- The multi-threaded ref `g` (`0x40`, the call's and its caller's frame's)
holding `w` (`0x80`). -/
def lK : List (Nat × Obj) := [(0x40, refO (-2) 0x80), (0x80, cO (-1))]

def VK : AllocView := ⟨.ofList lK, [], []⟩

def rdK : ByteReader := readerOf lK

def σK : RunState := mkσ VK rdK (heldOf [(0x40, 2)])

def sK : CallState := CallState.entry [0x40] VK rdK

def rdK' : ByteReader := writeBytes rdK 0x40 (refO (-2) 0).encode

/-- After the take: `g` null, the call holding `w`. -/
def tK : CallState :=
  ⟨{ sK.view with heap := sK.view.heap.set 0x40 ((refO (-2) 0x80).1, .sealed .ref 16 [0]) }, rdK',
    fun q => sK.held q + (refO (-2) 0x80).2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q,
    sK.raw, sK.resv⟩

/-- The state `RefSwapOK`'s retention clause compares with. -/
def gK' : GState :=
  { σK.g with V := { σK.g.V with heap := σK.g.V.heap.set 0x40 ((refO (-2) 0x80).1, .sealed .ref 16 [0]) } }

/-- The caller's frame, holding `g`; the suspended level below it has
the same frame and protects `w`. -/
def RK : Nat → Nat := fun q => if q = 0x40 then 1 else 0

def ΨK : RetPolicy := [((· = 0x80), RK)]

/-- The frame retains `w` through `g`'s slot. -/
theorem hsK : StableReach RK σK.g 0x80 :=
  .edge (o := refO (-2) 0x80) (.root (show 1 ≤ RK 0x40 by decide)) rfl (by decide) trivial

/-- The active level protects `w` too, retained by its frame. -/
theorem discK : Discipline (· = 0x80) RK σK :=
  disc_gen ⟨globalCount_of_check (l := lK) (by decide), fun _ h => nomatch h⟩
    (le_held2 (by decide) fun q e => by simp [RK, e]) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact hsK)
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show σK.g.V.heap 0x80 = some (cO (-1)) from rfl) ho
      exact absurd hu (by decide))

/-- **A real stack**: the suspended level's frame is within the active one. -/
theorem keep_frames : RetPolicy.FramesBelow RK ΨK := fun P R hm q => by
  rw [ΨK, List.mem_singleton] at hm; cases hm; exact Nat.le_refl _

/-- **A nested call's stack**: what the suspended level protects the
active one does (`TRun.nestFromP`'s `hQ`). -/
theorem keep_nest : ∀ P R, (P, R) ∈ ΨK → ∀ a, P a → a = 0x80 := fun P R hm a hP => by
  rw [ΨK, List.mem_singleton] at hm; cases hm; exact hP

theorem effK : RefSwapEffect A (fun _ => False) .take sK 0x40 tK :=
  ⟨refO (-2) 0x80, 16, 0x80, 0, rdK', .root (.inl (show 0 < sK.held 0x40 by decide)), rfl, rfl,
    ⟨by decide, rfl⟩, .inl ⟨by decide, .inl rfl⟩, fun q => by rw [refs_null]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoK : σK.g.V.heap 0x40 = some (refO (-2) 0x80) := rfl

theorem hbK : tK.view.heap 0x40 = some ((refO (-2) 0x80).1, .sealed .ref 16 [0]) := by
  simp [tK, LeanHeap.set]

/-- **The take's retention fails**: before it, `RK` retains `w` through
`g`'s slot; after, nothing reaches `w`. -/
theorem keep_needed : ¬ RefSwapDom ΨK (· = 0x80) RK sK.held σK .take 0x40 tK := fun h => by
  have hk := ((h _ _ hoK hbK).1 (by decide)).1.2.2.2.1
  have h' : StableReach RK gK' 0x80 :=
    hk _ RK (List.mem_cons_of_mem _ (List.mem_singleton_self _)) 0x80 (cO (-1)) rfl rfl (by decide) hsK
  have hr : ∀ c, 1 ≤ RK c → c = 0x40 := fun c hc => by
    by_cases e : c = 0x40
    · exact e
    · simp [RK, e] at hc
  have he : ∀ y c o, y = 0x40 → gK'.logHeap.stable y = some o →
      gK'.L.count (.stale y c) < o.2.refs.count c → True → c = 0x40 := fun y c o hy ho hlt _ => by
    subst hy
    have e : gK'.logHeap.stable 0x40 = some ((refO (-2) 0x80).1, .sealed .ref 16 [0]) := rfl
    obtain rfl := Option.some.inj (ho.symm.trans e)
    rw [refs_null] at hlt; simp at hlt
  exact absurd (reach_within hr he h') (by decide)

/-- At the take, the other three residuals hold: `g` is at a negative
count, and a take is no put. -/
theorem keep_others : RSelf RK sK σK 0x40 tK ∧ RPut (· = 0x80) (fun _ => False) σK .take 0x40 ∧
    RUpd ΨK (· = 0x80) RK σK 0x40 tK :=
  ⟨fun o _ ho _ hrc => by rw [pin hoK ho] at hrc; exact absurd hrc (by decide),
    (fun _ _ _ _ _ e => nomatch e),
    fun o _ ho _ hrc => by rw [pin hoK ho] at hrc; exact absurd hrc (by decide)⟩

/-- At the take, every premise of `RefSwapEffect.refSwapDom` but the
residuals holds. -/
theorem keep_prem : RPrem (· = 0x80) (fun _ => False) RK (fun _ => False) .take sK σK 0x40 tK :=
  ⟨effK, mkσ_at _ _ _, discK, GState.callIdle_nil rfl, fun _ h => h.elim⟩

/-- **`hkeep`'s gate holds at the take**: the frame's only root is `g`,
so no path from another root avoids it. -/
theorem keep_noAvoid :
    ¬ OwnedReach σK.g.logHeap.stable σK.g.L (· ≠ 0x40) (fun r => 1 ≤ RK r ∧ r ≠ 0x40) 0x80 :=
  not_reach_of_no_root fun r ⟨h1, h2⟩ => by simp [RK, h2] at h1

/-- **`hkeep`'s second gate holds at the take**: `g`'s new body, null,
has no slot through which `w` could be retained. -/
theorem keep_noNew : ¬ ∃ y, y ≠ 0x40 ∧ σK.g.L.count (.stale 0x40 y) < (ObjBody.sealed .ref 16 [0]).refs.count y ∧
    OwnedReach σK.g.logHeap.stable σK.g.L (· ≠ 0x40) (· = y) 0x80 := fun ⟨_, _, hlt, _⟩ => by
  rw [refs_null] at hlt; simp at hlt

/-- **`hkeep` is needed**: it fails at the take, every other hypothesis
of `RefSwapEffect.refSwapDom` holding there. -/
theorem keep_fails : ¬ RKeep ΨK (· = 0x80) RK σK .take 0x40 tK := fun hk =>
  keep_needed (keep_prem.1.refSwapDom keep_prem.2.1 keep_prem.2.2.1 keep_prem.2.2.2.1 keep_prem.2.2.2.2
    keep_others.1 keep_others.2.1 hk keep_others.2.2)

/-! ## `hput`: a put into the slot an open get window emptied -/

section PutWindow

open LeanObjectModelTests.GetWindow

theorem hoJ : τJ.g.V.heap 0x100 = some (gPHdr, .sealed .ref 16 [0]) := by simp [τJ, wJ, LeanHeap.set]

theorem hbJ : tJ.view.heap 0x100 = some (gPHdr, .sealed .ref 16 [3]) := by simp [tJ, LeanHeap.set]

/-- **The put's window check fails** (`GetWindow.put_not_ownRefx`): `g`
persistent at count 0, the window `refGet 0x100 0x40 .open` in flight. -/
theorem put_window_needed : ¬ RefSwapDom [] (fun _ => False) hfJ cJ.held τJ .put 0x100 tJ := fun h => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hw, -⟩ := put_not_ownRefx
  exact hw (((h _ _ hoJ hbJ).1 (by decide)).2 rfl)

/-- The getter's global `g` is rooted: persistent, not being deleted. -/
theorem rootsJ : ∀ g, g = 0x100 →
    0 < hfJ g ∨ (∃ o, cJ.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ τJ.g.D := fun g hg => by
  subst hg; exact .inr ⟨⟨_, hoJ, rfl⟩, List.not_mem_nil⟩

/-- At the put, the other three residuals hold: `g` is at count 0, and a
put is checked by `hput` alone on the atomic path. -/
theorem put_others : RSelf hfJ cJ τJ 0x100 tJ ∧ RKeep [] (fun _ => False) hfJ τJ .put 0x100 tJ ∧
    RUpd [] (fun _ => False) hfJ τJ 0x100 tJ :=
  ⟨fun o _ ho _ hrc => by rw [pin hoJ ho] at hrc; exact absurd hrc (by decide),
    fun _ _ _ _ _ hk => absurd rfl hk,
    fun o _ ho _ hrc => by rw [pin hoJ ho] at hrc; exact absurd hrc (by decide)⟩

/-- At the put, every premise of `RefSwapEffect.refSwapDom` but the
residuals holds. -/
theorem put_prem : RPrem (fun _ => False) (fun _ => False) hfJ (· = 0x100) .put cJ τJ 0x100 tJ :=
  ⟨putEffect, put_not_ownRefx.2.1, put_not_ownRefx.2.2.1, put_not_ownRefx.2.2.2.2.1, rootsJ⟩

/-- **`hput` is needed**: it fails at the put, every other hypothesis
of `RefSwapEffect.refSwapDom` holding there. -/
theorem put_fails : ¬ RPut (fun _ => False) (fun _ => False) τJ .put 0x100 := fun hput =>
  put_window_needed (put_prem.1.refSwapDom put_prem.2.1 put_prem.2.2.1 put_prem.2.2.2.1 put_prem.2.2.2.2
    put_others.1 hput put_others.2.1 put_others.2.2)

end PutWindow

/-! ## `hput` with content: a put beside an open get window (PutContent)

`GetWindow.lean`'s J world with a second persistent ref `x` (`0x140`),
null: another thread's get has its window open on `g` (`0x100`, its own
lender, `.persistent []`), and the call puts the scalar `3` into `x`.
Every antecedent of `hput` holds at `x` (`put_guard_*2`: count `0`,
shared by count, `Q x → Pw x` with both empty, the exchange a put), the
operations in flight are not empty (`put_pend2`), and the window check
is computed over them (`put_content2`: the one open window saves `g`'s
word, not `x`'s); the same check at `g` fails in the same state
(`put_contrast2`). With the other three residuals off their guards
(`put_others2`) and every other premise holding (`put_prem2`),
`RefSwapEffect.refSwapDom` gives the put's domain (`put_dom2`). -/

section PutContent

open LeanObjectModelTests.GetWindow

/-- The loaded heap with a second persistent ref `x` (`0x140`), null. -/
def lI2 : List (Nat × Obj) :=
  [(0x40, RelySteps.box 0), (0x100, lI.gbI), (0x140, (gPHdr, .sealed .ref 16 [0]))]

/-- `g` with its slot taken, encoded; `x` unchanged. -/
def lWI2 : List (Nat × Obj) :=
  [(0x40, RelySteps.box 0), (0x100, (gPHdr, .sealed .ref 16 [0])), (0x140, (gPHdr, .sealed .ref 16 [0]))]

/-- `x` holding the scalar `3`, after the put. -/
def lPut2 : List (Nat × Obj) :=
  [(0x40, RelySteps.box 0), (0x100, (gPHdr, .sealed .ref 16 [0])), (0x140, gPut)]

/-- The loaded state, no thread holding anything. -/
def sJ2 : GState :=
  ⟨⟨.ofList lI2, [], []⟩, readerOf lI2, heldOf [], [], [], [], [], [], [], []⟩

/-- The self-lent window open on `g`, as in `GetWindow.wJ`. -/
def wJ2 : GState :=
  { sJ2 with
    V := { sJ2.V with heap := sJ2.V.heap.set 0x100 (gPHdr, .sealed .ref 16 [0]) }
    rd := readerOf lWI2
    held := heldOf [(0x40, 1)]
    pend := [.refGet 0x100 0x40 .open (.persistent [])] }

def σJ2 : RunState := ⟨sJ2, fun _ => 0, fun _ => False, fun _ => False, none⟩

def τJ2 : RunState := ⟨wJ2, fun _ => 0, fun _ => False, fun _ => False, none⟩

/-- The opening writes only `g`'s storage. -/
theorem writesI2 : WritesOnly sJ2.rd wJ2.rd 0x100 (Obj.extent lI.gbI) := by
  intro x hx
  have hb : (RelySteps.box 0).encode.length = 16 := by decide
  have h1 : lI.gbI.encode.length = 16 := by decide
  have h2 : Obj.encode (gPHdr, ObjBody.sealed .ref 16 [0]) = g0P.encode := rfl
  have h2' : g0P.encode.length = 16 := by decide
  have he : lI.gbI.extent = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x100 ≤ x ∧ x < 0x100 + 16) := by omega
  simp only [sJ2, wJ2, readerOf, lI2, lWI2, List.find?_cons, hb, h1, h2, h2', hn, decide_false]

/-- The self-lent opening on `g`, as `GetWindow.openJ`. -/
theorem openJ2 :
    PendStep A (fun _ => 0) (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) sJ2 wJ2 := by
  refine PendStep.getOpen (x := 0x100) (w := 0x40) (h := gPHdr) (size := 16) (l := .persistent [])
    rfl (by decide) (by decide) List.not_mem_nil
    ⟨.inr (.inl ⟨rfl, lI.gbI, rfl, rfl⟩), (fun _ h => by cases h), List.not_mem_nil, fun _ h => by cases h⟩
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => rfl) rfl ?_ rfl rfl rfl rfl rfl rfl rfl
    writesI2 (fun _ => by decide)
  funext q
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wJ2, sJ2, heldOf, List.lookup, e, beq_false_of_ne e]

theorem pendHeldJ2_eq (q : Nat) : wJ2.pendHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wJ2, GState.pendHeld, PendingOp.parked, Lender.parkedAt, e]

theorem winHeldJ2_eq (q : Nat) : wJ2.winHeld q = if q = 0x40 then 1 else 0 := by
  by_cases e : q = 0x40
  · subst e; decide
  · simp [wJ2, GState.winHeld, PendingOp.winParked, e]

theorem offJ2 {x : Nat} (e : x ≠ 0x100) : wJ2.V.heap x = sJ2.V.heap x := by
  simp [wJ2, LeanHeap.set, e]

/-- The opening changes `g` alone. -/
theorem changedJ2 {x : Nat} (hx : sJ2.Changed wJ2 x) : x = 0x100 :=
  hx.elim (fun h => Classical.byContradiction fun e => h (offJ2 e)) fun hb =>
    hb.eq_of_writes writesI2 fun z o hz e => by
      have hm := mem_of_lookup (l := lI2) hz
      simp only [lI2, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact absurd rfl e

/-- Before the get, a state of the discipline: no thread holds anything,
`g`, `u` and `x` persistent. -/
theorem discJ2 : Discipline (fun _ => False) hfJ σJ2 where
  noCallLoan _ h := by cases h <;> first | rfl | (rename_i h'; cases h')
  inv := ⟨globalCount_of_check (l := lI2) (hl := []) (by decide), fun _ h => by cases h⟩
  markHeld_le := RunState.markHeld_le_of_nil rfl fun q => Nat.zero_le _
  committed := RunState.committed_of_nil rfl fun q => Nat.zero_le _
  pendWF := GState.PendingWF.nil
  pendPublic := GState.pendPublic_nil
  ledgerWF := GState.ledgerWF_of_clean rfl
  sharedClosed := GState.sharedClosed_of_ofList lI2
  present _ h := h.elim
  notDeleting _ h := h.elim
  retained _ _ h := h.elim
  owned _ _ h := h.elim
  staleSource _ _ h := absurd h (by simp [σJ2, sJ2])
  deletions := .empty rfl rfl
  tokens := ⟨fun _ h => h.elim, fun _ h => by rcases h with h | h <;> cases h⟩
  reserved _ h := absurd h (GState.not_reserved_nil rfl _)
  marked _ h := absurd h List.not_mem_nil
  reservedLive _ h := absurd h (GState.not_reserved_nil rfl _)
  disjoint := List.nodup_nil
  reservedPrivate _ h := absurd h (GState.not_reserved_nil rfl _)
  markedShared _ h := absurd h (GState.not_marked_nil rfl _)
  pendingEdge := .of_nil (by simp [σJ2, sJ2]) fun _ _ => by simp [σJ2, sJ2]
  markedHidden _ h := absurd h (GState.not_marked_nil rfl _)
  callParked := (GState.callIdle_nil rfl).callParked_le _
  callMark := (GState.callIdle_nil rfl).callMark
  callOne := (GState.callIdle_nil rfl).callOne

/-- The self-lent opening is another thread's step, as `GetWindow.otherJ`. -/
theorem otherJ2 : OtherStep A [] (fun _ => False) hfJ (fun _ => 0)
    (fun q => if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) σJ2 τJ2 := by
  refine ⟨.pending openJ2 (fun _ _ _ _ _ h => h), RunState.notCall_of_nil rfl rfl fun q => ?_,
    fun q => ?_, rfl, fun x hx => ?_,
    fun x o' y hx hy => ?_, fun x o ho hu hne => ?_, fun x o o' y ho ho' hlt _ _ => ?_, rfl, rfl,
    (fun _ h => by rcases h with h | h <;> cases h), fun _ _ _ _ hne => absurd rfl hne,
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ h => absurd h (GState.not_reserved_nil rfl _),
    fun _ hw _ => absurd hw (by simp [σJ2, sJ2, GState.writers]), rfl, .inr (.inl openJ2),
    fun _ h => absurd h (by simp [σJ2, sJ2]), fun op h => by
      have hz : ∀ l : List PendingOp, (∀ o ∈ l, o.callLent = false) → l.count op = 0 :=
        fun l hl => List.count_eq_zero.mpr fun hm => by rw [hl _ hm] at h; cases h
      rw [hz _ (by simp [τJ2, wJ2, PendingOp.callLent]), hz _ (by simp [σJ2, sJ2, PendingOp.callLent])]⟩
  · exact Nat.zero_le _
  · rw [GState.markHeld_nil rfl]
    show 0 + 0 + hfJ q + 0 + wJ2.pendHeld q + sJ2.L.count (.incPending q) ≤
      sJ2.held q + min (if q = 0x40 ∧ ¬ IsScalar 0x40 then 1 else 0) (wJ2.winHeld q - sJ2.winHeld q)
    rw [pendHeldJ2_eq, winHeldJ2_eq]
    by_cases e : q = 0x40
    · subst e; decide
    · simp [hfJ, sJ2, e]
  · have hx' : x = 0x100 ∨ x = 0x40 := by
      rcases hx with hx | hx
      · exact .inl (changedJ2 hx)
      · by_cases e : x = 0x40
        · exact .inr e
        · simp [e] at hx
    rcases hx' with rfl | rfl
    · exact .inr (.inl (.root (.inr ⟨⟨lI.gbI, rfl, rfl⟩, List.not_mem_nil⟩)))
    · exact .inr (.inl (.root (.inr ⟨⟨RelySteps.box 0, rfl, rfl⟩, List.not_mem_nil⟩)))
  · by_cases e : x = 0x100
    · subst e; cases hx; simp [ObjBody.refs] at hy
    · rw [show τJ2.g.V.heap x = σJ2.g.V.heap x from offJ2 e] at hx; rw [hx] at hy
      exact absurd hy (Nat.lt_irrefl _)
  · obtain rfl : x = 0x100 := changedJ2 hne
    cases ho; exact absurd hu (by decide)
  · by_cases e : x = 0x100
    · subst e; cases ho'; simp [ObjBody.refs] at hlt
    · rw [show τJ2.g.V.heap x = σJ2.g.V.heap x from offJ2 e, ho] at ho'; cases ho'
      exact absurd hlt (Nat.lt_irrefl _)

/-- **The discipline with the window open**, through `OtherStep.discipline`. -/
theorem discJ2' : Discipline (fun _ => False) hfJ τJ2 := (otherJ2.discipline discJ2).2.1

/-- The call's state at `τJ2`: it holds nothing, and reads `x` as a global. -/
def cJ2 : CallState := ⟨wJ2.V, wJ2.rd, fun _ => 0, [], []⟩

/-- The call's state after the put of `3` into `x`. -/
def tJ2 : CallState :=
  ⟨{ wJ2.V with heap := wJ2.V.heap.set 0x140 (gPHdr, .sealed .ref 16 [3]) }, readerOf lPut2,
    fun q => 0 + (ObjBody.sealed .ref 16 [0]).refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    [], []⟩

theorem hoJ2 : τJ2.g.V.heap 0x140 = some (gPHdr, .sealed .ref 16 [0]) := by
  first
  | rfl
  | simp [τJ2, wJ2, sJ2, lI2, LeanHeap.set, LeanHeap.ofList, List.lookup]

theorem hbJ2 : tJ2.view.heap 0x140 = some (gPHdr, .sealed .ref 16 [3]) := by
  simp [tJ2, LeanHeap.set]

/-- The put writes only `x`'s storage. -/
theorem writesPut2 :
    WritesOnly wJ2.rd (readerOf lPut2) 0x140 (Obj.extent (gPHdr, .sealed .ref 16 [0])) := by
  intro x hx
  have hb : (RelySteps.box 0).encode.length = 16 := by decide
  have h1 : gPut.encode.length = 16 := by decide
  have h2 : Obj.encode (gPHdr, ObjBody.sealed .ref 16 [0]) = g0P.encode := rfl
  have h2' : g0P.encode.length = 16 := by decide
  have he : Obj.extent (gPHdr, ObjBody.sealed .ref 16 [0]) = 16 := by decide
  rw [he] at hx
  have hn : ¬ (0x140 ≤ x ∧ x < 0x140 + 16) := by omega
  simp only [wJ2, readerOf, lPut2, lWI2, List.find?_cons, hb, h1, h2, h2', hn, decide_false]

/-- **The put into `x` is a contract exchange** (`RefSwapEffect` at `.put`): the
old word null, the new the scalar `3`, on the atomic path (`x` persistent,
at count 0). -/
theorem effJ2 : RefSwapEffect A (· = 0x140) .put cJ2 0x140 tJ2 :=
  ⟨(gPHdr, .sealed .ref 16 [0]), 16, 0, 3, readerOf lPut2, .root (.inr rfl), hoJ2, rfl,
    ⟨rfl, by decide⟩, .inl ⟨by decide, .inr (.inl (by decide))⟩,
    fun q => by rw [refs_3]; exact Nat.zero_le _, writesPut2, by decide, rfl⟩

/-- The call's global `x` is rooted: persistent, not being deleted. -/
theorem rootsJ2 : ∀ g, g = 0x140 →
    0 < hfJ g ∨ (∃ o, cJ2.view.heap g = some o ∧ o.1.rc = 0) ∧ g ∉ τJ2.g.D := fun g hg => by
  subst hg; exact .inr ⟨⟨_, hoJ2, rfl⟩, List.not_mem_nil⟩

/-- At the put, every premise of `RefSwapEffect.refSwapDom` but the
residuals holds. -/
theorem put_prem2 :
    RPrem (fun _ => False) (fun _ => False) hfJ (· = 0x140) .put cJ2 τJ2 0x140 tJ2 :=
  ⟨effJ2, ⟨rfl, rfl, rfl, fun _ => by simp [τJ2, cJ2], (fun _ h => nomatch h),
    (fun _ h => nomatch h), List.nodup_nil⟩, discJ2', GState.callIdle_nil rfl, rootsJ2⟩

/-- At the put, the other three residuals are off their guards: `x` at
count 0 (`hself`, `hupd`), the exchange a put (`hkeep`). -/
theorem put_others2 : RSelf hfJ cJ2 τJ2 0x140 tJ2 ∧ RKeep [] (fun _ => False) hfJ τJ2 .put 0x140 tJ2 ∧
    RUpd [] (fun _ => False) hfJ τJ2 0x140 tJ2 :=
  ⟨fun o _ ho _ hrc => by rw [pin hoJ2 ho] at hrc; exact absurd hrc (by decide),
    fun _ _ _ _ _ hk => absurd rfl hk,
    fun o _ ho _ hrc => by rw [pin hoJ2 ho] at hrc; exact absurd hrc (by decide)⟩

/-- `hput`'s guards at `x`: the count nonpositive, -/
theorem put_guard_rc2 : ∀ o, τJ2.g.V.heap 0x140 = some o → o.1.rc ≤ 0 := fun o ho => by
  rw [pin hoJ2 ho]; decide

/-- the ref shared by count, -/
theorem put_guard_shared2 : ∀ o, τJ2.g.V.heap 0x140 = some o → isUnshared o.1.rc = false :=
  fun o ho => by rw [pin hoJ2 ho]; decide

/-- `Q x → Pw x` (both empty), -/
theorem put_guard_QPw2 : (fun _ : Nat => False) 0x140 → (fun _ : Nat => False) 0x140 := id

/-- and the exchange a put. -/
theorem put_guard_put2 : (RefOp.put : RefOp) = .put := rfl

/-- So every antecedent of `hput` holds at `x`, and its conclusion is
reached. -/
theorem put_guards2 : ∃ o, τJ2.g.V.heap 0x140 = some o ∧ o.1.rc ≤ 0 ∧ isUnshared o.1.rc = false ∧
    ((fun _ : Nat => False) 0x140 → (fun _ : Nat => False) 0x140) ∧ (RefOp.put : RefOp) = .put :=
  ⟨_, hoJ2, put_guard_rc2 _ hoJ2, put_guard_shared2 _ hoJ2, put_guard_QPw2, put_guard_put2⟩

/-- The operations in flight are not empty: the get's window on `g`. -/
theorem put_pend2 : τJ2.g.pend ≠ [] := by simp [τJ2, wJ2]

/-- **`hput` holds, computed**: the one window in flight saves `g`'s
word, not `x`'s. -/
theorem put_content2 : RPut (fun _ => False) (fun _ => False) τJ2 .put 0x140 :=
  fun _ _ _ _ _ _ op hop => by
    obtain rfl : op = .refGet 0x100 0x40 .open (.persistent []) := List.mem_singleton.mp hop
    simp [PendingOp.getWord?]

/-- The same check at `g` fails in the same state: its window is open. -/
theorem put_contrast2 : ¬ ∀ op ∈ τJ2.g.pend, op.getWord? 0x100 = none := fun h => by
  have hop : PendingOp.refGet 0x100 0x40 .open (.persistent []) ∈ τJ2.g.pend :=
    List.mem_singleton_self _
  have := h _ hop
  simp [PendingOp.getWord?] at this

/-- **The put's domain, derived**, its four residuals discharged and
`hput` by the computed check. -/
theorem put_dom2 : RefSwapDom [] (fun _ => False) hfJ cJ2.held τJ2 .put 0x140 tJ2 :=
  put_prem2.1.refSwapDom put_prem2.2.1 put_prem2.2.2.1 put_prem2.2.2.2.1 put_prem2.2.2.2.2
    put_others2.1 put_content2 put_others2.2.1 put_others2.2.2

end PutContent

/-! ## `hself`: a single-threaded ref stored into itself -/

/-- The single-threaded ref `x` (`0x40`) at count 1, null, held once by the call. -/
def lS : List (Nat × Obj) := [(0x40, refO 1 0)]

def VS : AllocView := ⟨.ofList lS, [], []⟩

def rdS : ByteReader := readerOf lS

def σS : RunState := mkσ VS rdS (heldOf [(0x40, 1)])

def sS : CallState := CallState.entry [0x40] VS rdS

def rdS' : ByteReader := writeBytes rdS 0x40 (refO 1 0x40).encode

/-- After the store: `x` holds itself, the call nothing. -/
def tS : CallState :=
  ⟨{ sS.view with heap := sS.view.heap.set 0x40 ((refO 1 0).1, .sealed .ref 16 [0x40]) }, rdS',
    fun q => sS.held q + (refO 1 0).2.refs.count q - (ObjBody.sealed .ref 16 [0x40]).refs.count q,
    sS.raw, sS.resv⟩

theorem discS : Discipline (fun _ => False) (fun _ => 0) σS :=
  disc_of ⟨globalCount_of_check (l := lS) (by decide), fun _ h => nomatch h⟩
    (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem refs_self : (ObjBody.sealed .ref 16 [0x40]).refs = [0x40] := by decide

theorem effS : RefSwapEffect A (fun _ => False) .put sS 0x40 tS :=
  ⟨refO 1 0, 16, 0, 0x40, rdS', .root (.inl (show 0 < sS.held 0x40 by decide)), rfl, rfl,
    ⟨rfl, by decide⟩, .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x40]).refs.count q ≤ argRefs [0x40] q
      rw [refs_self]
      by_cases e : q = 0x40
      · subst e; decide
      · simp [Ne.symm e],
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoS : σS.g.V.heap 0x40 = some (refO 1 0) := rfl

theorem hbS : tS.view.heap 0x40 = some ((refO 1 0).1, .sealed .ref 16 [0x40]) := by
  simp [tS, LeanHeap.set]

/-- **The self-store's authority fails**: the store takes in the call's
one reference to `x`, the caller's frame holds none, and no other object
owns an edge to `x`. -/
theorem self_store_needed : ¬ RefSwapDom [] (fun _ => False) (fun _ => 0) sS.held σS .put 0x40 tS :=
  fun h => by
  rcases ((h _ _ hoS hbS).2 (by decide)).1 with h | h | ⟨z, hz, -, oz, hoz, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact hz (single_heap hoz).1

/-- At the self-store, the other three residuals hold: `x` is at a
positive count, and no level protects anything. -/
theorem self_others : RPut (fun _ => False) (fun _ => False) σS .put 0x40 ∧
    RKeep [] (fun _ => False) (fun _ => 0) σS .put 0x40 tS ∧ RUpd [] (fun _ => False) (fun _ => 0) σS 0x40 tS :=
  ⟨fun o ho hrc => by rw [pin hoS ho] at hrc; exact absurd hrc (by decide),
    fun o _ ho _ hrc => by rw [pin hoS ho] at hrc; exact absurd hrc (by decide),
    fun _ _ _ _ _ _ P R hm _ _ _ hP => by rw [List.mem_singleton] at hm; cases hm; exact hP.elim⟩

/-- At the self-store, every premise of `RefSwapEffect.refSwapDom` but
the residuals holds. -/
theorem self_prem : RPrem (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False) .put sS σS 0x40 tS :=
  ⟨effS, mkσ_at _ _ _, discS, GState.callIdle_nil rfl, fun _ h => h.elim⟩

/-- **`hself` is needed**: it fails at the self-store, every other
hypothesis of `RefSwapEffect.refSwapDom` holding there. -/
theorem self_fails : ¬ RSelf (fun _ => 0) sS σS 0x40 tS := fun hself =>
  self_store_needed (self_prem.1.refSwapDom self_prem.2.1 self_prem.2.2.1 self_prem.2.2.2.1
    self_prem.2.2.2.2 hself self_others.1 self_others.2.1 self_others.2.2)

/-! ### `hself` with content: a self-store authorized by a real owning edge -/

/-- The single-threaded ref `x` (`0x40`, the call's, at count 2) holding
the constructor `a` (`0x80`), whose field is `x`: a cycle. -/
def lSP : List (Nat × Obj) := [(0x40, refO 2 0x80), (0x80, pO 0x40)]

def VSP : AllocView := ⟨.ofList lSP, [], []⟩

def rdSP : ByteReader := readerOf lSP

def σSP : RunState := mkσ VSP rdSP (heldOf [(0x40, 1)])

def sSP : CallState := CallState.entry [0x40] VSP rdSP

def rdSP' : ByteReader := writeBytes rdSP 0x40 (refO 2 0x40).encode

/-- After the swap storing `x` into its own slot: the call holding `a`,
not `x`. -/
def tSP : CallState :=
  ⟨{ sSP.view with heap := sSP.view.heap.set 0x40 ((refO 2 0x80).1, .sealed .ref 16 [0x40]) }, rdSP',
    fun q => sSP.held q + (refO 2 0x80).2.refs.count q - (ObjBody.sealed .ref 16 [0x40]).refs.count q,
    sSP.raw, sSP.resv⟩

theorem discSP : Discipline (fun _ => False) (fun _ => 0) σSP :=
  disc_of ⟨globalCount_of_check (l := lSP) (by decide), fun _ h => nomatch h⟩
    (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem effSP : RefSwapEffect A (fun _ => False) .swap sSP 0x40 tSP :=
  ⟨refO 2 0x80, 16, 0x80, 0x40, rdSP', .root (.inl (show 0 < sSP.held 0x40 by decide)), rfl, rfl,
    ⟨by decide, by decide⟩, .inr (by decide), fun q => by
      show (ObjBody.sealed .ref 16 [0x40]).refs.count q ≤ argRefs [0x40] q
      rw [refs_self]
      by_cases e : q = 0x40
      · subst e; decide
      · simp [Ne.symm e],
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoSP : σSP.g.V.heap 0x40 = some (refO 2 0x80) := rfl

theorem hbSP : tSP.view.heap 0x40 = some ((refO 2 0x80).1, .sealed .ref 16 [0x40]) := by
  simp [tSP, LeanHeap.set]

/-- **`hself`'s guards hold at the swap**: `x` at a positive count, the
new body a reference to `x` itself, the call holding no more of `x` than
the store takes in, the caller's frame none; so the authority's first two
disjuncts fail. -/
theorem selfP_guards :
    0 < (refO 2 0x80).1.rc ∧ 0 < (ObjBody.sealed .ref 16 [0x40]).refs.count 0x40 ∧
      sSP.held 0x40 ≤ (ObjBody.sealed .ref 16 [0x40]).refs.count 0x40 ∧ (fun _ : Nat => 0) 0x40 = 0 ∧
      ¬ ((ObjBody.sealed .ref 16 [0x40]).refs.count 0x40 < sSP.held 0x40 ∨ 0 < (fun _ : Nat => 0) 0x40) := by
  decide

/-- **The owning edge**: `a`, reached from `x`'s slot, owns its field's
edge to `x`. -/
theorem selfP_edge : CallAccessible (fun _ => 0) σSP 0x80 ∧ σSP.g.OwnsEdge 0x80 0x40 :=
  ⟨.edge (o := refO 2 0x80) (.root (.inl (show 0 < σSP.mine 0x40 + (fun _ : Nat => 0) 0x40 by decide)))
    rfl (by decide) trivial, pO 0x40, rfl, by decide⟩

/-- **`hself` holds at the swap**, by the owning edge. -/
theorem selfP_resid : RSelf (fun _ => 0) sSP σSP 0x40 tSP :=
  fun _ _ _ _ _ _ _ _ => ⟨0x80, by decide, selfP_edge⟩

/-- At the swap, the other three residuals hold: `x` is at a positive
count, and no level protects anything. -/
theorem selfP_others : RPut (fun _ => False) (fun _ => False) σSP .swap 0x40 ∧
    RKeep [] (fun _ => False) (fun _ => 0) σSP .swap 0x40 tSP ∧
    RUpd [] (fun _ => False) (fun _ => 0) σSP 0x40 tSP :=
  ⟨fun o ho hrc => by rw [pin hoSP ho] at hrc; exact absurd hrc (by decide),
    fun o _ ho _ hrc => by rw [pin hoSP ho] at hrc; exact absurd hrc (by decide),
    fun _ _ _ _ _ _ P R hm _ _ _ hP => by rw [List.mem_singleton] at hm; cases hm; exact hP.elim⟩

theorem selfP_prem :
    RPrem (fun _ => False) (fun _ => False) (fun _ => 0) (fun _ => False) .swap sSP σSP 0x40 tSP :=
  ⟨effSP, mkσ_at _ _ _, discSP, GState.callIdle_nil rfl, fun _ h => h.elim⟩

/-- **The self-store's domain derived**, its four residuals holding. -/
theorem selfP_dom : RefSwapDom [] (fun _ => False) (fun _ => 0) sSP.held σSP .swap 0x40 tSP :=
  selfP_prem.1.refSwapDom selfP_prem.2.1 selfP_prem.2.2.1 selfP_prem.2.2.2.1 selfP_prem.2.2.2.2
    selfP_resid selfP_others.1 selfP_others.2.1 selfP_others.2.2

/-- **The self-store's authority is the owning edge**: from the derived
domain, the first two disjuncts failing (`selfP_guards`). -/
theorem selfP_auth : ∃ z, z ≠ 0x40 ∧ CallAccessible (fun _ => 0) σSP z ∧ σSP.g.OwnsEdge z 0x40 := by
  rcases ((selfP_dom _ _ hoSP hbSP).2 (by decide)).1 with h | h | h
  · exact absurd (.inl h) selfP_guards.2.2.2.2
  · exact absurd (.inr h) selfP_guards.2.2.2.2
  · exact h

/-! ## `hupd`: a level's retention across a single-threaded store -/

/-- The single-threaded ref `p` (`0x40`, the call's and its caller's
frame's, at count 2) holding the
single-threaded ref `g` (`0x100`), which holds the multi-threaded `w`
(`0x180`). -/
def lU : List (Nat × Obj) := [(0x40, refO 2 0x100), (0x100, refO 1 0x180), (0x180, cO (-1))]

def VU : AllocView := ⟨.ofList lU, [], []⟩

def rdU : ByteReader := readerOf lU

def σU : RunState := mkσ VU rdU (heldOf [(0x40, 2)])

def sU : CallState := CallState.entry [0x40] VU rdU

def rdU' : ByteReader := writeBytes rdU 0x100 (refO 1 3).encode

/-- After the store of the scalar `3` into `g`: the call holding `w`. -/
def tU : CallState :=
  ⟨{ sU.view with heap := sU.view.heap.set 0x100 ((refO 1 0x180).1, .sealed .ref 16 [3]) }, rdU',
    fun q => sU.held q + (refO 1 0x180).2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    sU.raw, sU.resv⟩

/-- The state `UpdateKeeps` compares with. -/
def gU' : GState := (σU.liftIn [] tU σU.g.raw σU.g.resv).g

/-- The caller's frame, holding `p`, not `g`; the suspended level below
it has the same frame and protects `w`. -/
def RU : Nat → Nat := fun q => if q = 0x40 then 1 else 0

def ΨU : RetPolicy := [((· = 0x180), RU)]

/-- The frame retains `w` through `p`'s and `g`'s slots. -/
theorem hsU : StableReach RU σU.g 0x180 :=
  .edge (o := refO 1 0x180)
    (show StableReach RU σU.g 0x100 from
      .edge (o := refO 2 0x100) (.root (show 1 ≤ RU 0x40 by decide)) rfl (by decide) trivial) rfl
    (by decide) trivial

/-- The active level protects `w` too, retained by its frame. -/
theorem discU : Discipline (· = 0x180) RU σU :=
  disc_gen ⟨globalCount_of_check (l := lU) (by decide), fun _ h => nomatch h⟩
    (le_held2 (by decide) fun q e => by simp [RU, e]) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact hsU)
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show σU.g.V.heap 0x180 = some (cO (-1)) from rfl) ho
      exact absurd hu (by decide))

/-- **A real stack**: the suspended level's frame is within the active one. -/
theorem upd_frames : RetPolicy.FramesBelow RU ΨU := fun P R hm q => by
  rw [ΨU, List.mem_singleton] at hm; cases hm; exact Nat.le_refl _

/-- **A nested call's stack**: what the suspended level protects the
active one does (`TRun.nestFromP`'s `hQ`). -/
theorem upd_nest : ∀ P R, (P, R) ∈ ΨU → ∀ a, P a → a = 0x180 := fun P R hm a hP => by
  rw [ΨU, List.mem_singleton] at hm; cases hm; exact hP

theorem effU : RefSwapEffect A (fun _ => False) .swap sU 0x100 tU :=
  ⟨refO 1 0x180, 16, 0x180, 3, rdU',
    .edge (o := refO 2 0x100) (.root (.inl (show 0 < sU.held 0x40 by decide))) rfl (by decide),
    rfl, rfl, ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs_3]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoU : σU.g.V.heap 0x100 = some (refO 1 0x180) := rfl

theorem hbU : tU.view.heap 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := by
  simp [tU, LeanHeap.set]

/-- **The store's retention fails**: `RU` passes `UpdateKeeps`' guard
(`RU g = 0`), `p`'s slot keeps `g` from being exclusive, and before the
store `RU` retains `w` through `p` and `g`; after, nothing reaches `w`. -/
theorem upd_needed : ¬ RefSwapDom ΨU (· = 0x180) RU sU.held σU .swap 0x100 tU := fun h => by
  have hk := ((h _ _ hoU hbU).2 (by decide)).2
  have h' : StableReach RU gU' 0x180 :=
    hk _ RU (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide) 0x180 (cO (-1)) rfl rfl
      (by decide) hsU
  have hr : ∀ c, 1 ≤ RU c → c = 0x40 ∨ c = 0x100 := fun c hc => by
    by_cases e : c = 0x40
    · exact .inl e
    · simp [RU, e] at hc
  have he : ∀ y c o, (y = 0x40 ∨ y = 0x100) → gU'.logHeap.stable y = some o →
      gU'.L.count (.stale y c) < o.2.refs.count c → True → c = 0x40 ∨ c = 0x100 :=
      fun y c o hy ho hlt _ => by
    rcases hy with rfl | rfl
    · have e : gU'.logHeap.stable 0x40 = some (refO 2 0x100) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [show (refO 2 0x100).2.refs = [0x100] by decide] at hlt
      exact .inr (List.mem_singleton.mp (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)))
    · have e : gU'.logHeap.stable 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [refs_3] at hlt; simp at hlt
  rcases reach_within hr he h' with e | e <;> exact absurd e (by decide)

/-- At the store, the other three residuals hold: the new body holds no
reference to `g`, and `g` is at a positive count. -/
theorem upd_others : RSelf RU sU σU 0x100 tU ∧ RPut (· = 0x180) (fun _ => False) σU .swap 0x100 ∧
    RKeep ΨU (· = 0x180) RU σU .swap 0x100 tU :=
  ⟨fun o b ho hb _ hc => by
      obtain rfl := pin hoU ho
      rw [hbU] at hb; cases hb; rw [refs_3] at hc; simp at hc,
    fun o ho hrc => by rw [pin hoU ho] at hrc; exact absurd hrc (by decide),
    fun o _ ho _ hrc => by rw [pin hoU ho] at hrc; exact absurd hrc (by decide)⟩

/-- At the store, every premise of `RefSwapEffect.refSwapDom` but the
residuals holds. -/
theorem upd_prem : RPrem (· = 0x180) (fun _ => False) RU (fun _ => False) .swap sU σU 0x100 tU :=
  ⟨effU, mkσ_at _ _ _, discU, GState.callIdle_nil rfl, fun _ h => h.elim⟩

/-- **`hupd`'s gates hold at the store**: `p`'s slot keeps `g` from
being exclusive, and the frame's only root is `p`, whose only path to
`w` is through `g`. -/
theorem upd_gates :
    ¬ (RU 0x100 = 0 ∧ ∀ z oz, σU.g.V.heap z = some oz →
      oz.2.stable.refs.count 0x100 ≤ σU.g.L.count (.stale z 0x100)) ∧
    ¬ OwnedReach σU.g.logHeap.stable σU.g.L (· ≠ 0x100) (fun r => 1 ≤ RU r ∧ r ≠ 0x100) 0x180 := by
  refine ⟨fun ⟨_, h⟩ => absurd (h 0x40 (refO 2 0x100) rfl) (by decide), fun h => ?_⟩
  have := reach_within (S := (· = 0x40))
    (fun c ⟨hc, _⟩ => by
      by_cases e : c = 0x40
      · exact e
      · simp [RU, e] at hc)
    (fun y c o hy ho hlt hp => by
      subst hy
      have e : σU.g.logHeap.stable 0x40 = some (refO 2 0x100) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [show (refO 2 0x100).2.refs = [0x100] by decide] at hlt
      exact absurd (List.mem_singleton.mp
        (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))) hp) h
  exact absurd this (by decide)

/-- **`hupd`'s third gate holds at the store**: `g`'s new body, the
scalar `3`, has no slot through which `w` could be retained. -/
theorem upd_noNew : ¬ ∃ y, y ≠ 0x100 ∧ σU.g.L.count (.stale 0x100 y) < (ObjBody.sealed .ref 16 [3]).refs.count y ∧
    OwnedReach σU.g.logHeap.stable σU.g.L (· ≠ 0x100) (· = y) 0x180 := fun ⟨_, _, hlt, _⟩ => by
  rw [refs_3] at hlt; simp at hlt

/-- **`hupd` is needed**: it fails at the store, every other hypothesis
of `RefSwapEffect.refSwapDom` holding there. -/
theorem upd_fails : ¬ RUpd ΨU (· = 0x180) RU σU 0x100 tU := fun hupd =>
  upd_needed (upd_prem.1.refSwapDom upd_prem.2.1 upd_prem.2.2.1 upd_prem.2.2.2.1 upd_prem.2.2.2.2
    upd_others.1 upd_others.2.1 upd_others.2.2 hupd)

/-! ## The derivation doing work: retention through another stable path

At each of these states every premise of `RefSwapEffect.refSwapDom` and
every residual holds, so the theorem gives `RefSwapDom`. The protected
object is retained after the exchange because the derivation finds the
other stable path to it (`StableReach.keep_of_avoid`), not through the
ref's dropped slot. Each residual's guards hold there but one
(`*P_guards`): the gate that no path from another of the frame's roots
avoids the ref fails, by that path (`*P_avoid`), so the residual holds
(`*P_resid`). The retention after is then proved (`*P_retained`), and
not through the ref (`*P_notVia*`). -/

/-- The call's reference to `0x40` and a frame holding `0x40` and `r`
once each, within `0x40` held twice and `r` once. -/
theorem le_held_two {hf : Nat → Nat} {r : Nat} (h40 : hf 0x40 ≤ 1) (hrr : hf r ≤ 1)
    (hne : ∀ q, q ≠ 0x40 → q ≠ r → hf q = 0) (q : Nat) :
    argRefs [0x40] q + hf q ≤ heldOf [(0x40, 2), (r, 1)] q := by
  by_cases e : q = 0x40
  · subst e; have : argRefs [0x40] 0x40 = 1 := by decide
    rw [this]; simp [heldOf]; omega
  · rw [argRefs_ne e]
    by_cases e' : q = r
    · subst e'; have hb : (q == 0x40) = false := beq_false_of_ne e
      simp [heldOf, List.lookup, hb]; omega
    · rw [hne q e e']; exact Nat.zero_le _

/-! ### `hkeep`: a take, the object kept through another root -/

/-- The multi-threaded ref `g` (`0x40`, the call's and its caller's
frame's) holding `w` (`0x80`), and the constructor `r` (`0xC0`, the
frame's) whose field is `w`. -/
def lKP : List (Nat × Obj) := [(0x40, refO (-2) 0x80), (0x80, cO (-2)), (0xC0, pO 0x80)]

def VKP : AllocView := ⟨.ofList lKP, [], []⟩

def rdKP : ByteReader := readerOf lKP

def σKP : RunState := mkσ VKP rdKP (heldOf [(0x40, 2), (0xC0, 1)])

def sKP : CallState := CallState.entry [0x40] VKP rdKP

def rdKP' : ByteReader := writeBytes rdKP 0x40 (refO (-2) 0).encode

/-- After the take: `g` null, the call holding `w`. -/
def tKP : CallState :=
  ⟨{ sKP.view with heap := sKP.view.heap.set 0x40 ((refO (-2) 0x80).1, .sealed .ref 16 [0]) }, rdKP',
    fun q => sKP.held q + (refO (-2) 0x80).2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q,
    sKP.raw, sKP.resv⟩

/-- The state `RefSwapOK`'s retention clause compares with. -/
def gKP' : GState :=
  { σKP.g with V := { σKP.g.V with heap := σKP.g.V.heap.set 0x40 ((refO (-2) 0x80).1, .sealed .ref 16 [0]) } }

/-- The caller's frame, holding `g` and `r`; the suspended level below it
has the same frame and protects `w`. -/
def RKP : Nat → Nat := fun q => if q = 0x40 ∨ q = 0xC0 then 1 else 0

def ΨKP : RetPolicy := [((· = 0x80), RKP)]

/-- The frame retains `w` through `g`'s slot. -/
theorem hsKP : StableReach RKP σKP.g 0x80 :=
  .edge (o := refO (-2) 0x80) (.root (show 1 ≤ RKP 0x40 by decide)) rfl (by decide) trivial

/-- **The other stable path**: from `r`, by its field, never visiting `g`. -/
theorem keepP_avoid :
    OwnedReach σKP.g.logHeap.stable σKP.g.L (· ≠ 0x40) (fun r => 1 ≤ RKP r ∧ r ≠ 0x40) 0x80 :=
  .edge (o := pO 0x80) (.root (show 1 ≤ RKP 0xC0 ∧ (0xC0 : Nat) ≠ 0x40 by decide)) rfl (by decide)
    (show (0x80 : Nat) ≠ 0x40 by decide)

/-- The active level protects `w` too, retained by its frame. -/
theorem discKP : Discipline (· = 0x80) RKP σKP :=
  disc_gen ⟨globalCount_of_check (l := lKP) (by decide), fun _ h => nomatch h⟩
    (le_held_two (by decide) (by decide) fun q e e' => by simp [RKP, e, e'])
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact hsKP)
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show σKP.g.V.heap 0x80 = some (cO (-2)) from rfl) ho
      exact absurd hu (by decide))

/-- **A real stack**: the suspended level's frame is within the active one. -/
theorem keepP_frames : RetPolicy.FramesBelow RKP ΨKP := fun P R hm q => by
  rw [ΨKP, List.mem_singleton] at hm; cases hm; exact Nat.le_refl _

/-- **A nested call's stack**: what the suspended level protects the
active one does (`TRun.nestFromP`'s `hQ`). -/
theorem keepP_nest : ∀ P R, (P, R) ∈ ΨKP → ∀ a, P a → a = 0x80 := fun P R hm a hP => by
  rw [ΨKP, List.mem_singleton] at hm; cases hm; exact hP

theorem effKP : RefSwapEffect A (fun _ => False) .take sKP 0x40 tKP :=
  ⟨refO (-2) 0x80, 16, 0x80, 0, rdKP', .root (.inl (show 0 < sKP.held 0x40 by decide)), rfl, rfl,
    ⟨by decide, rfl⟩, .inl ⟨by decide, .inl rfl⟩, fun q => by rw [refs_null]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoKP : σKP.g.V.heap 0x40 = some (refO (-2) 0x80) := rfl

theorem hbKP : tKP.view.heap 0x40 = some ((refO (-2) 0x80).1, .sealed .ref 16 [0]) := by
  simp [tKP, LeanHeap.set]

/-- **`hkeep`'s guards hold at the take, but the avoiding-path gate**: `g`
at a negative count, a take, `w` multi-threaded, retained by the frame
through `g`, not held by it, `g` retained, no re-entry through `g`'s new
(null) slot, and `w` itself the target of the slot the take drops,
reached without `g`. -/
theorem keepP_guards :
    (refO (-2) 0x80).1.rc ≤ 0 ∧ RefOp.take ≠ .put ∧ σKP.g.V.heap 0x80 = some (cO (-2)) ∧
      (cO (-2)).1.rc < 0 ∧ StableReach RKP σKP.g 0x80 ∧ RKP 0x80 = 0 ∧ StableReach RKP σKP.g 0x40 ∧
      (¬ ∃ y, y ≠ 0x40 ∧ σKP.g.L.count (.stale 0x40 y) < (ObjBody.sealed .ref 16 [0]).refs.count y ∧
        OwnedReach σKP.g.logHeap.stable σKP.g.L (· ≠ 0x40) (· = y) 0x80) ∧
      ∃ z, z ≠ 0x40 ∧ (ObjBody.sealed .ref 16 [0]).refs.count z < (refO (-2) 0x80).2.refs.count z ∧
        OwnedReach σKP.g.logHeap.stable σKP.g.L (· ≠ 0x40) (· = z) 0x80 :=
  ⟨by decide, (fun e => nomatch e), rfl, by decide, hsKP, by decide,
    .root (show 1 ≤ RKP 0x40 by decide),
    (fun ⟨_, _, hlt, _⟩ => by rw [refs_null] at hlt; simp at hlt),
    0x80, by decide, by decide, .root rfl⟩

/-- **`hkeep` holds at the take**: at each level (both protect `w` with
the frame `RKP`), the avoiding path refutes the configuration. -/
theorem keepP_resid : RKeep ΨKP (· = 0x80) RKP σKP .take 0x40 tKP :=
  fun _ _ _ _ _ _ P R hm a _ hP _ _ _ _ _ hav _ => by
    have hR : R = RKP ∧ a = 0x80 := by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨rfl, hP⟩
      · rw [ΨKP, List.mem_singleton] at hm; cases hm; exact ⟨rfl, hP⟩
    obtain ⟨rfl, rfl⟩ := hR
    exact (hav keepP_avoid).elim

/-- At the take, the other three residuals hold: `g` is at a negative
count, and a take is no put. -/
theorem keepP_others : RSelf RKP sKP σKP 0x40 tKP ∧ RPut (· = 0x80) (fun _ => False) σKP .take 0x40 ∧
    RUpd ΨKP (· = 0x80) RKP σKP 0x40 tKP :=
  ⟨fun o _ ho _ hrc => by rw [pin hoKP ho] at hrc; exact absurd hrc (by decide),
    (fun _ _ _ _ _ e => nomatch e),
    fun o _ ho _ hrc => by rw [pin hoKP ho] at hrc; exact absurd hrc (by decide)⟩

theorem keepP_prem : RPrem (· = 0x80) (fun _ => False) RKP (fun _ => False) .take sKP σKP 0x40 tKP :=
  ⟨effKP, mkσ_at _ _ _, discKP, GState.callIdle_nil rfl, fun _ h => h.elim⟩

/-- **The take's domain derived**, its four residuals holding. -/
theorem keepP_dom : RefSwapDom ΨKP (· = 0x80) RKP sKP.held σKP .take 0x40 tKP :=
  keepP_prem.1.refSwapDom keepP_prem.2.1 keepP_prem.2.2.1 keepP_prem.2.2.2.1 keepP_prem.2.2.2.2
    keepP_others.1 keepP_others.2.1 keepP_resid keepP_others.2.2

/-- **The suspended level keeps `w` across the take**, from the derived
domain's retention clause. -/
theorem keepP_retained : StableReach RKP gKP' 0x80 :=
  ((keepP_dom _ _ hoKP hbKP).1 (by decide)).1.2.2.2.1 _ RKP
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)) 0x80 (cO (-2)) rfl rfl (by decide) hsKP

/-- **Not through `g`**: after the take, nothing beyond `g` is reached
from it, so the retention is by the other path. -/
theorem keepP_notViaG : ¬ OwnedReach gKP'.logHeap.stable gKP'.L (fun _ => True) (· = 0x40) 0x80 :=
  fun h => absurd (reach_within (S := (· = 0x40)) (fun _ h => h)
    (fun y c o hy ho hlt _ => by
      subst hy
      have e : gKP'.logHeap.stable 0x40 = some ((refO (-2) 0x80).1, .sealed .ref 16 [0]) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [refs_null] at hlt; simp at hlt) h) (by decide)

/-! ### `hupd`: a store, the object kept through another root -/

/-- The single-threaded ref `p` (`0x40`, the call's and its caller's
frame's, at count 2) holding the single-threaded ref `g` (`0x100`),
which holds the multi-threaded `w` (`0x180`); the constructor `r`
(`0x1C0`, the frame's) whose field is `w`. -/
def lUP : List (Nat × Obj) :=
  [(0x40, refO 2 0x100), (0x100, refO 1 0x180), (0x180, cO (-2)), (0x1C0, pO 0x180)]

def VUP : AllocView := ⟨.ofList lUP, [], []⟩

def rdUP : ByteReader := readerOf lUP

def σUP : RunState := mkσ VUP rdUP (heldOf [(0x40, 2), (0x1C0, 1)])

def sUP : CallState := CallState.entry [0x40] VUP rdUP

def rdUP' : ByteReader := writeBytes rdUP 0x100 (refO 1 3).encode

/-- After the store of the scalar `3` into `g`: the call holding `w`. -/
def tUP : CallState :=
  ⟨{ sUP.view with heap := sUP.view.heap.set 0x100 ((refO 1 0x180).1, .sealed .ref 16 [3]) }, rdUP',
    fun q => sUP.held q + (refO 1 0x180).2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    sUP.raw, sUP.resv⟩

/-- The state `UpdateKeeps` compares with. -/
def gUP' : GState := (σUP.liftIn [] tUP σUP.g.raw σUP.g.resv).g

/-- The caller's frame, holding `p` and `r`, not `g`; the suspended level
below it has the same frame and protects `w`. -/
def RUP : Nat → Nat := fun q => if q = 0x40 ∨ q = 0x1C0 then 1 else 0

def ΨUP : RetPolicy := [((· = 0x180), RUP)]

/-- The frame retains `g` through `p`'s slot. -/
theorem hsUPg : StableReach RUP σUP.g 0x100 :=
  .edge (o := refO 2 0x100) (.root (show 1 ≤ RUP 0x40 by decide)) rfl (by decide) trivial

/-- The frame retains `w` through `p`'s and `g`'s slots. -/
theorem hsUP : StableReach RUP σUP.g 0x180 :=
  .edge (o := refO 1 0x180) hsUPg rfl (by decide) trivial

/-- **The other stable path**: from `r`, by its field, never visiting `g`. -/
theorem updP_avoid :
    OwnedReach σUP.g.logHeap.stable σUP.g.L (· ≠ 0x100) (fun r => 1 ≤ RUP r ∧ r ≠ 0x100) 0x180 :=
  .edge (o := pO 0x180) (.root (show 1 ≤ RUP 0x1C0 ∧ (0x1C0 : Nat) ≠ 0x100 by decide)) rfl (by decide)
    (show (0x180 : Nat) ≠ 0x100 by decide)

/-- The active level protects `w` too, retained by its frame. -/
theorem discUP : Discipline (· = 0x180) RUP σUP :=
  disc_gen ⟨globalCount_of_check (l := lUP) (by decide), fun _ h => nomatch h⟩
    (le_held_two (by decide) (by decide) fun q e e' => by simp [RUP, e, e'])
    rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => by subst h; rfl) (fun _ _ h _ _ => by subst h; exact hsUP)
    (fun _ o h ho hu => by
      subst h; obtain rfl := pin (show σUP.g.V.heap 0x180 = some (cO (-2)) from rfl) ho
      exact absurd hu (by decide))

/-- **A real stack**: the suspended level's frame is within the active one. -/
theorem updP_frames : RetPolicy.FramesBelow RUP ΨUP := fun P R hm q => by
  rw [ΨUP, List.mem_singleton] at hm; cases hm; exact Nat.le_refl _

/-- **A nested call's stack**: what the suspended level protects the
active one does (`TRun.nestFromP`'s `hQ`). -/
theorem updP_nest : ∀ P R, (P, R) ∈ ΨUP → ∀ a, P a → a = 0x180 := fun P R hm a hP => by
  rw [ΨUP, List.mem_singleton] at hm; cases hm; exact hP

theorem effUP : RefSwapEffect A (fun _ => False) .swap sUP 0x100 tUP :=
  ⟨refO 1 0x180, 16, 0x180, 3, rdUP',
    .edge (o := refO 2 0x100) (.root (.inl (show 0 < sUP.held 0x40 by decide))) rfl (by decide),
    rfl, rfl, ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs_3]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoUP : σUP.g.V.heap 0x100 = some (refO 1 0x180) := rfl

theorem hbUP : tUP.view.heap 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := by
  simp [tUP, LeanHeap.set]

/-- **`hupd`'s guards hold at the store, but the avoiding-path gate**: `g`
at a positive count, not exclusive (`p`'s slot), the frame holding no
reference to `g`, `w` multi-threaded, retained through `p` and `g`, not
held by the frame, `g` retained, no re-entry through `g`'s new slot
(the scalar `3`), and `w` the target of the slot the store drops,
reached without `g`. -/
theorem updP_guards :
    0 < (refO 1 0x180).1.rc ∧
      ¬ (RUP 0x100 = 0 ∧ ∀ z oz, σUP.g.V.heap z = some oz →
        oz.2.stable.refs.count 0x100 ≤ σUP.g.L.count (.stale z 0x100)) ∧
      RUP 0x100 ≤ RUP 0x100 ∧ σUP.g.V.heap 0x180 = some (cO (-2)) ∧ (cO (-2)).1.rc < 0 ∧
      StableReach RUP σUP.g 0x180 ∧ RUP 0x180 = 0 ∧ StableReach RUP σUP.g 0x100 ∧
      (¬ ∃ y, y ≠ 0x100 ∧ σUP.g.L.count (.stale 0x100 y) < (ObjBody.sealed .ref 16 [3]).refs.count y ∧
        OwnedReach σUP.g.logHeap.stable σUP.g.L (· ≠ 0x100) (· = y) 0x180) ∧
      ∃ z, z ≠ 0x100 ∧ (ObjBody.sealed .ref 16 [3]).refs.count z < (refO 1 0x180).2.refs.count z ∧
        OwnedReach σUP.g.logHeap.stable σUP.g.L (· ≠ 0x100) (· = z) 0x180 :=
  ⟨by decide, (fun ⟨_, h⟩ => absurd (h 0x40 (refO 2 0x100) rfl) (by decide)), Nat.le_refl _, rfl,
    by decide, hsUP, by decide, hsUPg,
    (fun ⟨_, _, hlt, _⟩ => by rw [refs_3] at hlt; simp at hlt),
    0x180, by decide, by decide, .root rfl⟩

/-- **`hupd` holds at the store**: at each level (both protect `w` with
the frame `RUP`), the avoiding path refutes the configuration. -/
theorem updP_resid : RUpd ΨUP (· = 0x180) RUP σUP 0x100 tUP :=
  fun _ _ _ _ _ _ P R hm _ a _ hP _ _ _ _ _ hav _ => by
    have hR : R = RUP ∧ a = 0x180 := by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨rfl, hP⟩
      · rw [ΨUP, List.mem_singleton] at hm; cases hm; exact ⟨rfl, hP⟩
    obtain ⟨rfl, rfl⟩ := hR
    exact (hav updP_avoid).elim

/-- At the store, the other three residuals hold: the new body holds no
reference to `g`, and `g` is at a positive count. -/
theorem updP_others : RSelf RUP sUP σUP 0x100 tUP ∧ RPut (· = 0x180) (fun _ => False) σUP .swap 0x100 ∧
    RKeep ΨUP (· = 0x180) RUP σUP .swap 0x100 tUP :=
  ⟨fun o b ho hb _ hc => by
      obtain rfl := pin hoUP ho
      rw [hbUP] at hb; cases hb; rw [refs_3] at hc; simp at hc,
    fun o ho hrc => by rw [pin hoUP ho] at hrc; exact absurd hrc (by decide),
    fun o _ ho _ hrc => by rw [pin hoUP ho] at hrc; exact absurd hrc (by decide)⟩

theorem updP_prem : RPrem (· = 0x180) (fun _ => False) RUP (fun _ => False) .swap sUP σUP 0x100 tUP :=
  ⟨effUP, mkσ_at _ _ _, discUP, GState.callIdle_nil rfl, fun _ h => h.elim⟩

/-- **The store's domain derived**, its four residuals holding. -/
theorem updP_dom : RefSwapDom ΨUP (· = 0x180) RUP sUP.held σUP .swap 0x100 tUP :=
  updP_prem.1.refSwapDom updP_prem.2.1 updP_prem.2.2.1 updP_prem.2.2.2.1 updP_prem.2.2.2.2
    updP_others.1 updP_others.2.1 updP_others.2.2 updP_resid

/-- **The suspended level keeps `w` across the store**, from the derived
domain's update rule. -/
theorem updP_retained : StableReach RUP gUP' 0x180 :=
  ((updP_dom _ _ hoUP hbUP).2 (by decide)).2 _ RUP (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    (by decide) 0x180 (cO (-2)) rfl rfl (by decide) hsUP

/-- **Not through `p` and `g`**: after the store, nothing beyond `p` and
`g` is reached from `p`, so the retention is by the other path. -/
theorem updP_notViaP : ¬ OwnedReach gUP'.logHeap.stable gUP'.L (fun _ => True) (· = 0x40) 0x180 := fun h => by
  have he : ∀ y c o, (y = 0x40 ∨ y = 0x100) → gUP'.logHeap.stable y = some o →
      gUP'.L.count (.stale y c) < o.2.refs.count c → True → c = 0x40 ∨ c = 0x100 :=
      fun y c o hy ho hlt _ => by
    rcases hy with rfl | rfl
    · have e : gUP'.logHeap.stable 0x40 = some (refO 2 0x100) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [show (refO 2 0x100).2.refs = [0x100] by decide] at hlt
      exact .inr (List.mem_singleton.mp (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)))
    · have e : gUP'.logHeap.stable 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [refs_3] at hlt; simp at hlt
  rcases reach_within (fun c hc => .inl hc) he h with e | e <;> exact absurd e (by decide)

/-! ### The exclusion: the residuals' configuration admits no retention -/

/-- **At the counterexamples the configuration occurs**: `keep_fails`'
take and `upd_fails`' store meet every guard, and there the theorems
`StableReach.keep_guards_excl` and `RefSwapEffect.upd_guards_excl`
refute retention after, as `keep_needed` and `upd_needed` find. -/
theorem keep_excl : ¬ StableReach RK gK' 0x80 :=
  StableReach.keep_guards_excl discK.pendWF hoK keep_noAvoid keep_noNew
    ⟨0x80, by decide, by decide, .root rfl⟩

theorem upd_excl : ¬ StableReach RU gU' 0x180 :=
  effU.upd_guards_excl (mkσ_at _ _ _) discU.pendWF hoU hbU upd_gates.2 upd_noNew
    ⟨0x180, by decide, by decide, .root rfl⟩

/-! ## The derivation used -/

/-- The four residuals at `ApplyRefSet`'s multi-threaded swap: `g` at a
negative count, a swap, the levels protecting nothing. -/
theorem atomic_resid {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = ApplyRefSet.V₁) :
    RSelf hf (CallState.entry ApplyRefSet.rxs ApplyRefSet.V₁ ApplyRefSet.rd₁) κ 0x100 ApplyRefSet.t₁ ∧
      RPut ApplyS.tQ (fun _ => False) κ .swap 0x100 ∧ RKeep Ψ ApplyS.tQ hf κ .swap 0x100 ApplyRefSet.t₁ ∧
      RUpd Ψ ApplyS.tQ hf κ 0x100 ApplyRefSet.t₁ := by
  have ho : κ.g.V.heap 0x100 = some (ApplyRefSet.gO (-2) 0x40) := by rw [hV]; rfl
  refine ⟨fun o _ ho' _ hrc => by rw [pin ho ho'] at hrc; exact absurd hrc (by decide),
    (fun _ _ _ _ _ e => nomatch e), fun _ _ _ _ _ _ P R hm a _ hP => ?_,
    fun o _ ho' _ hrc => by rw [pin ho ho'] at hrc; exact absurd hrc (by decide)⟩
  rcases List.mem_cons.mp hm with e | hm
  · cases e; exact hP.elim
  · exact (hΨ P R hm a hP).elim

/-- **`ApplyRefSet.rSwapDom`'s domain derived**: the multi-threaded
swap's `RefSwapOK` (its closure over `v` by `DisciplineP.reach_shared`,
its lender check by `DisciplineP.refSwap_notLender`, with no premise on
the operations in flight) from the theorem, its four residuals
discharged (`atomic_resid`). -/
theorem atomic_derived {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = ApplyRefSet.V₁) (hrd : κ.g.rd = ApplyRefSet.rd₁)
    (hm : κ.mine = argRefs ApplyRefSet.rxs) (hmt : ∀ b, ¬ κ.mineTok b) (hmk : κ.g.marks = [])
    (hd : Discipline ApplyS.tQ hf κ) :
    RefSwapDom Ψ ApplyS.tQ hf (CallState.entry ApplyRefSet.rxs ApplyRefSet.V₁ ApplyRefSet.rd₁).held κ .swap
      0x100 ApplyRefSet.t₁ :=
  have r := atomic_resid (hf := hf) hΨ hV
  ApplyRefSet.swapEffect.refSwapDom
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
    hd (GState.callIdle_nil hmk) (fun _ h => h.elim) r.1 r.2.1 r.2.2.1 r.2.2.2

/-- The four residuals at `ApplyRefSetST`'s single-threaded store: the
new body holds no reference to `g`, `g` at a positive count, the levels
protecting nothing. -/
theorem st_resid {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = ApplyRefSetST.V₁) :
    RSelf hf (CallState.entry ApplyRefSet.rxs ApplyRefSetST.V₁ ApplyRefSetST.rd₁) κ 0x100
        ApplyRefSetST.t₁ ∧
      RPut ApplyS.tQ (fun _ => False) κ .swap 0x100 ∧ RKeep Ψ ApplyS.tQ hf κ .swap 0x100 ApplyRefSetST.t₁ ∧
      RUpd Ψ ApplyS.tQ hf κ 0x100 ApplyRefSetST.t₁ := by
  have ho : κ.g.V.heap 0x100 = some (ApplyRefSet.gO 2 0x40) := by rw [hV]; rfl
  refine ⟨fun o b ho' hb _ hc => ?_,
    fun o ho' hrc => by rw [pin ho ho'] at hrc; exact absurd hrc (by decide),
    fun o _ ho' _ hrc => by rw [pin ho ho'] at hrc; exact absurd hrc (by decide),
    fun _ _ _ _ _ _ P R hm _ a _ hP => ?_⟩
  · obtain rfl := pin ho ho'
    rw [show ApplyRefSetST.t₁.view.heap 0x100 = some (ApplyRefSet.gO 2 0x80) from rfl] at hb
    cases hb
    rw [ApplyRefSet.refs_g80] at hc; exact absurd hc (by decide)
  · rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hP.elim
    · exact (hΨ P R hm a hP).elim

/-- **`ApplyRefSetST.rSwapDom`'s domain derived**: the single-threaded
store's authority from the theorem's first case (the call's reference
to `g` beyond what the store takes in), its four residuals discharged
(`st_resid`). -/
theorem st_derived {Ψ : RetPolicy} {hf : Nat → Nat} {κ : RunState}
    (hΨ : ∀ P R, (P, R) ∈ Ψ → ∀ a, ¬ P a) (hV : κ.g.V = ApplyRefSetST.V₁)
    (hrd : κ.g.rd = ApplyRefSetST.rd₁) (hm : κ.mine = argRefs ApplyRefSet.rxs) (hmt : ∀ b, ¬ κ.mineTok b)
    (hmk : κ.g.marks = []) (hd : Discipline ApplyS.tQ hf κ) :
    RefSwapDom Ψ ApplyS.tQ hf (CallState.entry ApplyRefSet.rxs ApplyRefSetST.V₁ ApplyRefSetST.rd₁).held κ
      .swap 0x100 ApplyRefSetST.t₁ :=
  have r := st_resid (hf := hf) hΨ hV
  ApplyRefSetST.swapEffect.refSwapDom
    ⟨hV, hrd, hm, fun b => ⟨fun h => (hmt b h).elim, fun h => absurd h List.not_mem_nil⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
    hd (GState.callIdle_nil hmk) (fun _ h => h.elim) r.1 r.2.1 r.2.2.1 r.2.2.2

/-! ## A borrowed field's store: the edge case -/

/-- The constructor `a` (`0x40`, the call's) whose field is the
single-threaded null ref `x` (`0x100`), which the call does not hold. -/
def lB : List (Nat × Obj) := [(0x40, pO 0x100), (0x100, refO 1 0)]

def VB : AllocView := ⟨.ofList lB, [], []⟩

def rdB : ByteReader := readerOf lB

def σB : RunState := mkσ VB rdB (heldOf [(0x40, 1)])

def sB : CallState := CallState.entry [0x40] VB rdB

def rdB' : ByteReader := writeBytes rdB 0x100 (refO 1 3).encode

/-- After the put of the scalar `3` into `x`. -/
def tB : CallState :=
  ⟨{ sB.view with heap := sB.view.heap.set 0x100 ((refO 1 0).1, .sealed .ref 16 [3]) }, rdB',
    fun q => sB.held q + (refO 1 0).2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    sB.raw, sB.resv⟩

theorem discB : Discipline (fun _ => False) (fun _ => 0) σB :=
  disc_of ⟨globalCount_of_check (l := lB) (by decide), fun _ h => nomatch h⟩
    (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem effB : RefSwapEffect A (fun _ => False) .put sB 0x100 tB :=
  ⟨refO 1 0, 16, 0, 3, rdB',
    .edge (o := pO 0x100) (.root (.inl (show 0 < sB.held 0x40 by decide))) rfl (by decide),
    rfl, rfl, ⟨rfl, by decide⟩, .inr (by decide), fun q => by rw [refs_3]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoB : σB.g.V.heap 0x100 = some (refO 1 0) := rfl

theorem hbB : tB.view.heap 0x100 = some ((refO 1 0).1, .sealed .ref 16 [3]) := by
  simp [tB, LeanHeap.set]

/-- The four residuals at the borrowed field's store: the new body holds
no reference to `x`, `x` at a positive count, no level protecting
anything. -/
theorem borrow_resid : RSelf (fun _ => 0) sB σB 0x100 tB ∧ RPut (fun _ => False) (fun _ => False) σB .put 0x100 ∧
    RKeep [] (fun _ => False) (fun _ => 0) σB .put 0x100 tB ∧ RUpd [] (fun _ => False) (fun _ => 0) σB 0x100 tB :=
  ⟨fun o b ho hb _ hc => by
      obtain rfl := pin hoB ho
      rw [hbB] at hb; cases hb; rw [refs_3] at hc; simp at hc,
    fun o ho hrc => by rw [pin hoB ho] at hrc; exact absurd hrc (by decide),
    fun o _ ho _ hrc => by rw [pin hoB ho] at hrc; exact absurd hrc (by decide),
    fun _ _ _ _ _ _ P R hm _ _ _ hP => by rw [List.mem_singleton] at hm; cases hm; exact hP.elim⟩

/-- **A borrowed field's store has its authority derived**: the call
holds no reference to `x` and its caller's frame none, but `a`, which
the call reaches, owns an edge to it (`Reachable.last_edge`,
`DisciplineP.ownsEdge_of_callAccessible`), the four residuals
discharged (`borrow_resid`). -/
theorem borrow_derived :
    ∃ z, z ≠ 0x100 ∧ CallAccessible (fun _ => 0) σB z ∧ σB.g.OwnsEdge z 0x100 := by
  have h := effB.refSwapDom (Ψ := []) (mkσ_at _ _ _) discB (GState.callIdle_nil rfl) (fun _ h => h.elim)
    borrow_resid.1 borrow_resid.2.1 borrow_resid.2.2.1 borrow_resid.2.2.2
  rcases ((h _ _ hoB hbB).2 (by decide)).1 with h | h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h

end LeanObjectModelTests.RefSwapDomDerive
