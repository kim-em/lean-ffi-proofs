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
a state meeting every other hypothesis of the theorem, the other three
residuals among them (`*_others`), `RefSwapDom` fails (`*_needed`), so
the residual fails there (`*_fails`):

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
-/

namespace LeanObjectModelTests.RefSwapDomDerive

open LeanObjectModel LeanObjectModelTests LeanObjectModelTests.GlobalInv
open LeanObjectModelTests.CallLift (disc_of single_heap argRefs_le argRefs_ne)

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
  ⟨⟨V, rd, held, [], [], [], [], [], [], []⟩, argRefs [0x40], fun _ => False, fun _ => False⟩

theorem mkσ_at (V : AllocView) (rd : ByteReader) (held : Nat → Nat) :
    (mkσ V rd held).At (CallState.entry [0x40] V rd) :=
  ⟨rfl, rfl, rfl, fun _ => by simp [mkσ, CallState.entry], (fun _ h => nomatch h), (fun _ h => nomatch h),
    List.nodup_nil⟩

/-- An object pinned by its heap entry. -/
theorem pin {H : LeanHeap} {x : Nat} {o₀ o : Obj} (h0 : H x = some o₀) (ho : H x = some o) : o = o₀ := by
  rw [h0] at ho; cases ho; rfl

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
      (∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) →
      StableReach R {σ.g with V := {σ.g.V with heap := σ.g.V.heap.set x (o.1, b)}} a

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
      (∃ z, z ≠ x ∧ b.refs.count z < o.2.refs.count z ∧
        OwnedReach σ.g.logHeap.stable σ.g.L (· ≠ x) (· = z) a) →
      StableReach R (σ.liftIn [] t σ.g.raw σ.g.resv).g a

/-- What is reached by owning edges stays in `S`, when the roots are in
it and its edges lead into it. -/
theorem reach_within {H : LeanHeap} {L : List InFlight} {roots S : Nat → Prop}
    (hr : ∀ c, roots c → S c)
    (he : ∀ y c o, S y → H y = some o → L.count (.stale y c) < o.2.refs.count c → S c) {c : Nat}
    (h : OwnedReach H L (fun _ => True) roots c) : S c := by
  induction h with
  | root h => exact hr _ h
  | @edge y c o _ ho hlt _ ih => exact he y c o ih ho hlt

theorem refs_null : (ObjBody.sealed .ref 16 [0]).refs = [] := by decide

theorem refs_3 : (ObjBody.sealed .ref 16 [3]).refs = [] := by decide

theorem writes16 (rd : ByteReader) (x : Nat) (o o' : Obj) (h : o.encode.length = 16)
    (h' : o'.extent = 16) : WritesOnly rd (writeBytes rd x o.encode) x o'.extent := fun z hz =>
  writeBytes_writesOnly rd x _ z (by omega)

/-! ## `hkeep`: a suspended level's retention across a take -/

/-- The multi-threaded ref `g` (`0x40`, the call's) holding `w` (`0x80`). -/
def lK : List (Nat × Obj) := [(0x40, refO (-1) 0x80), (0x80, cO (-1))]

def VK : AllocView := ⟨.ofList lK, [], []⟩

def rdK : ByteReader := readerOf lK

def σK : RunState := mkσ VK rdK (heldOf [(0x40, 1)])

def sK : CallState := CallState.entry [0x40] VK rdK

def rdK' : ByteReader := writeBytes rdK 0x40 (refO (-1) 0).encode

/-- After the take: `g` null, the call holding `w`. -/
def tK : CallState :=
  ⟨{ sK.view with heap := sK.view.heap.set 0x40 ((refO (-1) 0x80).1, .sealed .ref 16 [0]) }, rdK',
    fun q => sK.held q + (refO (-1) 0x80).2.refs.count q - (ObjBody.sealed .ref 16 [0]).refs.count q,
    sK.raw, sK.resv⟩

/-- The state `RefSwapOK`'s retention clause compares with. -/
def gK' : GState :=
  { σK.g with V := { σK.g.V with heap := σK.g.V.heap.set 0x40 ((refO (-1) 0x80).1, .sealed .ref 16 [0]) } }

/-- A suspended level whose frame holds `g`, protecting `w`. -/
def RK : Nat → Nat := fun q => if q = 0x40 then 1 else 0

def ΨK : RetPolicy := [((· = 0x80), RK)]

theorem discK : Discipline (fun _ => False) (fun _ => 0) σK :=
  disc_of ⟨globalCount_of_check (l := lK) (by decide), fun _ h => nomatch h⟩
    (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem effK : RefSwapEffect A (fun _ => False) .take sK 0x40 tK :=
  ⟨refO (-1) 0x80, 16, 0x80, 0, rdK', .root (.inl (show 0 < sK.held 0x40 by decide)), rfl, rfl,
    ⟨by decide, rfl⟩, .inl ⟨by decide, .inl rfl⟩, fun q => by rw [refs_null]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoK : σK.g.V.heap 0x40 = some (refO (-1) 0x80) := rfl

theorem hbK : tK.view.heap 0x40 = some ((refO (-1) 0x80).1, .sealed .ref 16 [0]) := by
  simp [tK, LeanHeap.set]

/-- **The take's retention fails**: before it, `RK` retains `w` through
`g`'s slot; after, nothing reaches `w`. -/
theorem keep_needed : ¬ RefSwapDom ΨK (fun _ => False) (fun _ => 0) sK.held σK .take 0x40 tK := fun h => by
  have hk := ((h _ _ hoK hbK).1 (by decide)).1.2.2.2.1
  have hs : StableReach RK σK.g 0x80 :=
    .edge (o := refO (-1) 0x80) (.root (show 1 ≤ RK 0x40 by decide)) rfl (by decide) trivial
  have h' : StableReach RK gK' 0x80 :=
    hk _ RK (List.mem_cons_of_mem _ (List.mem_singleton_self _)) 0x80 (cO (-1)) rfl rfl (by decide) hs
  have hr : ∀ c, 1 ≤ RK c → c = 0x40 := fun c hc => by
    by_cases e : c = 0x40
    · exact e
    · simp [RK, e] at hc
  have he : ∀ y c o, y = 0x40 → gK'.logHeap.stable y = some o →
      gK'.L.count (.stale y c) < o.2.refs.count c → c = 0x40 := fun y c o hy ho hlt => by
    subst hy
    have e : gK'.logHeap.stable 0x40 = some ((refO (-1) 0x80).1, .sealed .ref 16 [0]) := rfl
    obtain rfl := Option.some.inj (ho.symm.trans e)
    rw [refs_null] at hlt; simp at hlt
  exact absurd (reach_within hr he h') (by decide)

/-- At the take, the other three residuals hold: `g` is at a negative
count, and a take is no put. -/
theorem keep_others : RSelf (fun _ => 0) sK σK 0x40 tK ∧ RPut (fun _ => False) (fun _ => False) σK .take 0x40 ∧
    RUpd ΨK (fun _ => False) (fun _ => 0) σK 0x40 tK :=
  ⟨fun o _ ho _ hrc => by rw [pin hoK ho] at hrc; exact absurd hrc (by decide),
    (fun _ _ _ _ _ e => nomatch e),
    fun o _ ho _ hrc => by rw [pin hoK ho] at hrc; exact absurd hrc (by decide)⟩

/-- **`hkeep` is needed**: it fails at the take, every other hypothesis
of `RefSwapEffect.refSwapDom` holding there. -/
theorem keep_fails : ¬ RKeep ΨK (fun _ => False) (fun _ => 0) σK .take 0x40 tK := fun hk =>
  keep_needed (effK.refSwapDom (mkσ_at _ _ _) discK (GState.callIdle_nil rfl) (fun _ h => h.elim)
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

/-- **`hput` is needed**: it fails at the put, every other hypothesis
of `RefSwapEffect.refSwapDom` holding there. -/
theorem put_fails : ¬ RPut (fun _ => False) (fun _ => False) τJ .put 0x100 := fun hput =>
  put_window_needed (putEffect.refSwapDom put_not_ownRefx.2.1 put_not_ownRefx.2.2.1
    put_not_ownRefx.2.2.2.2.1 rootsJ put_others.1 hput put_others.2.1 put_others.2.2)

end PutWindow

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

/-- **`hself` is needed**: it fails at the self-store, every other
hypothesis of `RefSwapEffect.refSwapDom` holding there. -/
theorem self_fails : ¬ RSelf (fun _ => 0) sS σS 0x40 tS := fun hself =>
  self_store_needed (effS.refSwapDom (mkσ_at _ _ _) discS (GState.callIdle_nil rfl) (fun _ h => h.elim)
    hself self_others.1 self_others.2.1 self_others.2.2)

/-! ## `hupd`: a level's retention across a single-threaded store -/

/-- The single-threaded ref `p` (`0x40`, the call's) holding the
single-threaded ref `g` (`0x100`), which holds the multi-threaded `w`
(`0x180`). -/
def lU : List (Nat × Obj) := [(0x40, refO 1 0x100), (0x100, refO 1 0x180), (0x180, cO (-1))]

def VU : AllocView := ⟨.ofList lU, [], []⟩

def rdU : ByteReader := readerOf lU

def σU : RunState := mkσ VU rdU (heldOf [(0x40, 1)])

def sU : CallState := CallState.entry [0x40] VU rdU

def rdU' : ByteReader := writeBytes rdU 0x100 (refO 1 3).encode

/-- After the store of the scalar `3` into `g`: the call holding `w`. -/
def tU : CallState :=
  ⟨{ sU.view with heap := sU.view.heap.set 0x100 ((refO 1 0x180).1, .sealed .ref 16 [3]) }, rdU',
    fun q => sU.held q + (refO 1 0x180).2.refs.count q - (ObjBody.sealed .ref 16 [3]).refs.count q,
    sU.raw, sU.resv⟩

/-- The state `UpdateKeeps` compares with. -/
def gU' : GState := (σU.liftIn [] tU σU.g.raw σU.g.resv).g

/-- A level whose frame holds `p`, not `g`, protecting `w`. -/
def RU : Nat → Nat := fun q => if q = 0x40 then 1 else 0

def ΨU : RetPolicy := [((· = 0x180), RU)]

theorem discU : Discipline (fun _ => False) (fun _ => 0) σU :=
  disc_of ⟨globalCount_of_check (l := lU) (by decide), fun _ h => nomatch h⟩
    (argRefs_le (by decide)) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem effU : RefSwapEffect A (fun _ => False) .swap sU 0x100 tU :=
  ⟨refO 1 0x180, 16, 0x180, 3, rdU',
    .edge (o := refO 1 0x100) (.root (.inl (show 0 < sU.held 0x40 by decide))) rfl (by decide),
    rfl, rfl, ⟨by decide, by decide⟩, .inr (by decide), fun q => by rw [refs_3]; exact Nat.zero_le _,
    writes16 _ _ _ _ (by decide) (by decide), by decide, rfl⟩

theorem hoU : σU.g.V.heap 0x100 = some (refO 1 0x180) := rfl

theorem hbU : tU.view.heap 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := by
  simp [tU, LeanHeap.set]

/-- **The store's retention fails**: `RU` passes `UpdateKeeps`' guard
(`RU g = 0`), `p`'s slot keeps `g` from being exclusive, and before the
store `RU` retains `w` through `p` and `g`; after, nothing reaches `w`. -/
theorem upd_needed : ¬ RefSwapDom ΨU (fun _ => False) (fun _ => 0) sU.held σU .swap 0x100 tU := fun h => by
  have hk := ((h _ _ hoU hbU).2 (by decide)).2
  have hs1 : StableReach RU σU.g 0x100 :=
    .edge (o := refO 1 0x100) (.root (show 1 ≤ RU 0x40 by decide)) rfl (by decide) trivial
  have hs : StableReach RU σU.g 0x180 := .edge (o := refO 1 0x180) hs1 rfl (by decide) trivial
  have h' : StableReach RU gU' 0x180 :=
    hk _ RU (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide) 0x180 (cO (-1)) rfl rfl
      (by decide) hs
  have hr : ∀ c, 1 ≤ RU c → c = 0x40 ∨ c = 0x100 := fun c hc => by
    by_cases e : c = 0x40
    · exact .inl e
    · simp [RU, e] at hc
  have he : ∀ y c o, (y = 0x40 ∨ y = 0x100) → gU'.logHeap.stable y = some o →
      gU'.L.count (.stale y c) < o.2.refs.count c → c = 0x40 ∨ c = 0x100 := fun y c o hy ho hlt => by
    rcases hy with rfl | rfl
    · have e : gU'.logHeap.stable 0x40 = some (refO 1 0x100) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [show (refO 1 0x100).2.refs = [0x100] by decide] at hlt
      exact .inr (List.mem_singleton.mp (List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)))
    · have e : gU'.logHeap.stable 0x100 = some ((refO 1 0x180).1, .sealed .ref 16 [3]) := rfl
      obtain rfl := Option.some.inj (ho.symm.trans e)
      rw [refs_3] at hlt; simp at hlt
  rcases reach_within hr he h' with e | e <;> exact absurd e (by decide)

/-- At the store, the other three residuals hold: the new body holds no
reference to `g`, and `g` is at a positive count. -/
theorem upd_others : RSelf (fun _ => 0) sU σU 0x100 tU ∧ RPut (fun _ => False) (fun _ => False) σU .swap 0x100 ∧
    RKeep ΨU (fun _ => False) (fun _ => 0) σU .swap 0x100 tU :=
  ⟨fun o b ho hb _ hc => by
      obtain rfl := pin hoU ho
      rw [hbU] at hb; cases hb; rw [refs_3] at hc; simp at hc,
    fun o ho hrc => by rw [pin hoU ho] at hrc; exact absurd hrc (by decide),
    fun o _ ho _ hrc => by rw [pin hoU ho] at hrc; exact absurd hrc (by decide)⟩

/-- **`hupd` is needed**: it fails at the store, every other hypothesis
of `RefSwapEffect.refSwapDom` holding there. -/
theorem upd_fails : ¬ RUpd ΨU (fun _ => False) (fun _ => 0) σU 0x100 tU := fun hupd =>
  upd_needed (effU.refSwapDom (mkσ_at _ _ _) discU (GState.callIdle_nil rfl) (fun _ h => h.elim)
    upd_others.1 upd_others.2.1 upd_others.2.2 hupd)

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
