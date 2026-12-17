/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICore

/-!
# The contract check (PLAN.md, *Testing*)

`contractcheck OUT` reads the output of `core/fixtures/contracts.c` and
checks each runtime call against the model: counts against `incRefN`,
`decRef` and `decRefCold`, `lean_alloc_ctor`'s header and padding word against
`AllocCtor`, and `m_cs_sz` against `AllocSmallObjectCore` and
`AllocObject`.
-/

open LeanFFI

def hexVal (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

def hexBytes (s : String) : Option (List UInt8) :=
  if s.length % 2 != 0 then none else
  (List.range (s.length / 2)).mapM fun i =>
    (hexVal ((s.drop (2 * i)).take 2).toString).map UInt8.ofNat

/-- The failure a line shows, if any. -/
def checkLine (line : String) : Option String :=
  match line.splitOn " " with
  | ["inc", rc, n, rc'] =>
    match rc.toInt?, hexVal n, rc'.toInt? with
    | some rc, some n, some rc' =>
      if incRefN rc n = rc' then none else some s!"inc {rc} {n}: runtime {rc'}, model {incRefN rc n}"
    | _, _, _ => some s!"bad line {line}"
  | ["dec", rc, rc'] =>
    match rc.toInt?, rc'.toInt? with
    | some rc, some rc' =>
      if decRef rc = some rc' then none else some s!"dec {rc}: runtime {rc'}, model {decRef rc}"
    | _, _ => some s!"bad line {line}"
  | ["cold", rc, rc'] =>
    match rc.toInt?, rc'.toInt? with
    | some rc, some rc' =>
      if decRefCold rc = some rc' then none else some s!"cold {rc}: runtime {rc'}, model {decRefCold rc}"
    | _, _ => some s!"bad line {line}"
  | ["ctor", tag, n, ssz, hdr, last, _] =>
    match hexVal tag, hexVal n, hexVal ssz, hexBytes hdr with
    | some tag, some n, some ssz, some hdr =>
      let sz := align8 (ctorSize n ssz)
      if hdr != hdrBytes (ctorHdr tag n ssz) then some s!"ctor {tag} {n} {ssz}: header {hdr}"
      else if (ctorSize n ssz < sz) != (last != "-") then some s!"ctor {tag} {n} {ssz}: padding"
      else if last != "-" && hexBytes last != some (leBytes 8 0) then
        some s!"ctor {tag} {n} {ssz}: last word {last}"
      else none
    | _, _, _, _ => some s!"bad line {line}"
  | ["small", sz, cs] =>
    if (hexVal sz).map smallObjectCsSz == hexVal cs && (hexVal sz).isSome then none
    else some s!"small {sz}: m_cs_sz {cs}"
  | ["object", sz, cs, _] =>
    if hexVal cs == some objectCsSz then none else some s!"object {sz}: m_cs_sz {cs}"
  | ["incscalar", w] =>
    match hexVal w with
    | some w => if decide (IsScalar w) then none else some s!"incscalar {w}: not a tagged scalar"
    | none => some s!"bad line {line}"
  | [""] => none
  | _ => some s!"unparsed line {line}"

/-- The cases the fixture must cover: at least this many records of each
kind, and a padded constructor allocated in poisoned, reused storage. -/
def coverage (lines : List String) : List String := Id.run do
  let count (k : String) := (lines.filter (·.startsWith (k ++ " "))).length
  let mut bad := []
  for (k, n) in [("inc", 400), ("dec", 35), ("cold", 35), ("ctor", 9), ("small", 5), ("object", 6)] do
    if count k < n then bad := bad ++ [s!"only {count k} {k} records, expected {n}"]
  -- a padded constructor in reused, poisoned storage on each allocator
  -- path: `lean_alloc_small_object_core` and `mi_malloc`
  let poisoned (small : Bool) := lines.filter fun l => l.startsWith "ctor " &&
    match l.splitOn " " with
    | [_, _, n, ssz, _, last, "1"] =>
      last != "-" && match hexVal n, hexVal ssz with
        | some n, some ssz => (align8 (ctorSize n ssz) ≤ Layout.miSmallSizeMax) == small
        | _, _ => false
    | _ => false
  if (poisoned true).isEmpty then bad := bad ++ ["no small padded constructor in reused poisoned storage"]
  if (poisoned false).isEmpty then bad := bad ++ ["no large padded constructor in reused poisoned storage"]
  let objs := lines.filter fun l => l.startsWith "object " && l.endsWith " 1"
  if objs.isEmpty then bad := bad ++ ["no lean_alloc_object in reused poisoned storage"]
  if count "incscalar" < 3 then bad := bad ++ ["too few incscalar records"]
  return bad

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: contractcheck OUT"; return 2
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let bad := lines.filterMap checkLine ++ coverage lines
  for b in bad do IO.eprintln s!"contractcheck: {b}"
  let n := (lines.filter (· != "")).length
  IO.println s!"contractcheck: {n} runtime calls, {bad.length} failures"
  return if bad.isEmpty && n > 0 then 0 else 1
