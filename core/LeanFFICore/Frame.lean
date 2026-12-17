/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import LeanFFICore.Encodes

/-!
# Frames

`ObjAt rd a o` reads only the bytes of `o`'s extent, so a write outside
every object's extent preserves `Encodes`. The runtime contracts
(`LeanFFICore.Runtime`) are stated with these.
-/

@[expose] public section

namespace LeanFFI

/-- `rd'` agrees with `rd` on the `n` bytes from `a`. -/
def Agree (rd rd' : ByteReader) (a n : Nat) : Prop := ∀ x, a ≤ x → x < a + n → rd' x = rd x

/-- `rd'` agrees with `rd` outside the `n` bytes from `p`. -/
def WritesOnly (rd rd' : ByteReader) (p n : Nat) : Prop := ∀ x, (x < p ∨ p + n ≤ x) → rd' x = rd x

theorem BytesAt.frame {rd rd' : ByteReader} {a n b : Nat} {bs : List UInt8}
    (hag : Agree rd rd' a n) (hlo : a ≤ b) (hhi : b + bs.length ≤ a + n) (h : BytesAt rd b bs) :
    BytesAt rd' b bs := fun i hi => by
  rw [hag _ (by omega) (by omega)]; exact h i hi

theorem hdrBytes_length (h : ObjHdr) : (hdrBytes h).length = 8 := by
  simp [hdrBytes, rcBytes]

theorem align8_ge (n : Nat) : n ≤ align8 n := by unfold align8; omega

/-- A read at offset `off` inside the agreed span. -/
theorem BytesAt.frameOff {rd rd' : ByteReader} {a n off : Nat} {bs : List UInt8}
    (hag : Agree rd rd' a n) (hle : off + bs.length ≤ n) (h : BytesAt rd (a + off) bs) :
    BytesAt rd' (a + off) bs := h.frame hag (by omega) (by omega)

/-- A read at offset `off ≥ 8` inside the agreed body span. -/
theorem BytesAt.frameOff8 {rd rd' : ByteReader} {a n off : Nat} {bs : List UInt8}
    (hag : Agree rd rd' (a + 8) (n - 8)) (h8 : 8 ≤ off) (hle : off + bs.length ≤ n)
    (h : BytesAt rd (a + off) bs) : BytesAt rd' (a + off) bs := h.frame hag (by omega) (by omega)

/-- Every object is at least a header. -/
theorem Obj.extent_ge {o : Obj} (hwf : o.WF) : 8 ≤ o.extent := by
  obtain ⟨h, b⟩ := o
  cases b with
  | ctor objs sc =>
    simp only [Obj.extent, Layout.ctorObjsOff]
    have := align8_ge (8 + 8 * objs.length + sc.length); omega
  | array => simp only [Obj.extent, Layout.arrayDataOff]; omega
  | sarray => simp only [Obj.extent, Layout.sarrayDataOff]; omega
  | string => simp only [Obj.extent, Layout.stringDataOff]; omega
  | mpz size =>
    simp only [Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := hwf
    simp only [Obj.extent, Layout.mpzObjSize] at hk ⊢; omega
  | closure => simp only [Obj.extent, Layout.closureObjsOff]; omega
  | sealed k size fs =>
    simp only [Obj.WF] at hwf
    obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hwf
    simp only [Obj.extent]
    cases k <;> simp_all [OpaqueKind.fixedSize]

set_option linter.unusedSimpArgs false in
/-- A body reads only the bytes after the header, inside the extent. -/
theorem BodyAt.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} (hwf : o.WF)
    (hag : Agree rd rd' (a + 8) (o.extent - 8)) (hbody : BodyAt rd a o) : BodyAt rd' a o := by
  have h8 := Obj.extent_ge hwf
  obtain ⟨hd, b⟩ := o
  have hw := hwf
  simp only [Obj.WF] at hw
  obtain ⟨-, -, -, -, -, -, hw⟩ := hw
  cases b with
  | ctor objs sc =>
    simp only [BodyAt] at hbody ⊢
    obtain ⟨h1, h2⟩ := hbody
    have := align8_ge (8 + 8 * objs.length + sc.length)
    simp only [Obj.extent, Layout.ctorObjsOff] at hag h1 h2 ⊢
    rw [Nat.add_assoc] at h2 ⊢
    exact ⟨h1.frameOff8 hag (by omega) (by simp only [wordBytes_length]; omega),
      h2.frameOff8 hag (by omega) (by omega)⟩
  | array cap elems =>
    simp only [BodyAt] at hbody ⊢
    obtain ⟨h1, h2, h3⟩ := hbody
    simp only [Obj.extent, Layout.arrayDataOff, Layout.sarrayDataOff, Layout.stringDataOff, Layout.offSize, Layout.offCapacity, Layout.arrayDataOff] at hag h1 h2 h3 hw ⊢
    exact ⟨h1.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega), h2.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega),
      h3.frameOff8 hag (by omega) (by simp only [wordBytes_length]; omega)⟩
  | sarray cap data =>
    simp only [BodyAt] at hbody ⊢
    obtain ⟨h1, h2, h3⟩ := hbody
    simp only [Obj.extent, Layout.arrayDataOff, Layout.sarrayDataOff, Layout.stringDataOff, Layout.offSize, Layout.offCapacity, Layout.sarrayDataOff] at hag h1 h2 h3 hw ⊢
    exact ⟨h1.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega), h2.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega),
      h3.frameOff8 hag (by omega) (by omega)⟩
  | string cap len data =>
    simp only [BodyAt] at hbody ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hbody
    simp only [Obj.extent, Layout.arrayDataOff, Layout.sarrayDataOff, Layout.stringDataOff, Layout.offSize, Layout.offCapacity, Layout.offLength, Layout.stringDataOff] at hag h1 h2 h3 h4 hw ⊢
    exact ⟨h1.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega), h2.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega),
      h3.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega), h4.frameOff8 hag (by omega) (by simp only [leBytes_length, List.length_append, List.length_cons, List.length_nil]; omega)⟩
  | mpz size alloc d v =>
    simp only [BodyAt] at hbody ⊢
    obtain ⟨h1, h2, h3⟩ := hbody
    simp only [Layout.mpzObjSize] at hw
    simp only [Obj.extent] at hag
    simp only [Layout.offMpzAlloc, Layout.offMpzSize, Layout.offMpzD] at h1 h2 h3 ⊢
    exact ⟨h1.frameOff8 hag (by omega) (by simp only [leBytes_length]; omega),
      h2.frameOff8 hag (by omega) (by simp only [i32Bytes, leBytes_length]; omega),
      h3.frameOff8 hag (by omega) (by simp only [leBytes_length]; omega)⟩
  | closure fn ar fs =>
    simp only [BodyAt] at hbody ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hbody
    simp only [Obj.extent, Layout.closureObjsOff] at hag
    simp only [Layout.offFun, Layout.offArity, Layout.offNumFixed, Layout.closureObjsOff] at h1 h2 h3 h4 ⊢
    exact ⟨h1.frameOff8 hag (by omega) (by simp only [leBytes_length]; omega),
      h2.frameOff8 hag (by omega) (by simp only [leBytes_length]; omega),
      h3.frameOff8 hag (by omega) (by simp only [leBytes_length]; omega),
      h4.frameOff8 hag (by omega) (by simp only [WordsAt, wordBytes_length]; omega)⟩
  | sealed k size fs =>
    cases k with
    | external => simp only [BodyAt] at hbody
    | task =>
      simp only [BodyAt] at hbody ⊢
      obtain ⟨h1, h2⟩ := hbody
      simp only [OpaqueKind.fixedSize, OpaqueKind.slots] at hw
      simp only [Obj.extent] at hag
      exact ⟨h1.frameOff8 hag (by omega) (by simp only [WordsAt, wordBytes_length]; omega),
        h2.frameOff8 hag (by omega) (by simp only [leBytes_length]; omega)⟩
    | thunk | ref =>
      simp only [BodyAt] at hbody ⊢
      simp only [OpaqueKind.fixedSize, OpaqueKind.slots] at hw
      simp only [Obj.extent] at hag
      exact hbody.frameOff8 hag (by omega) (by simp only [WordsAt, wordBytes_length]; omega)

/-- `ObjAt` reads only the object's extent. -/
theorem ObjAt.frame {rd rd' : ByteReader} {a : Nat} {o : Obj} (hag : Agree rd rd' a o.extent)
    (h : ObjAt rd a o) : ObjAt rd' a o := by
  obtain ⟨hok, hwf, hhdr, hbody⟩ := h
  have h8 := Obj.extent_ge hwf
  refine ⟨hok, hwf, hhdr.frame hag (Nat.le_refl _) (by rw [hdrBytes_length]; omega), ?_⟩
  exact hbody.frame hwf fun x h1 h2 => hag x (by omega) (by omega)

/-- Objects outside the written bytes are still encoded. -/
theorem Encodes.frame {H : LeanHeap} {rd rd' : ByteReader}
    (hag : ∀ a o, H a = some o → Agree rd rd' a o.extent) (hE : Encodes H rd) : Encodes H rd' :=
  ⟨fun a o h => (hE.objAt h).frame (hag a o h), hE.2.1, hE.2.2⟩

/-- A write to a block disjoint from every object preserves `Encodes`. -/
theorem Encodes.writesOnly {H : LeanHeap} {rd rd' : ByteReader} {p n : Nat}
    (hw : WritesOnly rd rd' p n) (hdis : ∀ a o, H a = some o → p + n ≤ a ∨ a + o.extent ≤ p)
    (hE : Encodes H rd) : Encodes H rd' :=
  hE.frame fun a o h x hx1 hx2 => hw x (by rcases hdis a o h with h' | h' <;> omega)

end LeanFFI
