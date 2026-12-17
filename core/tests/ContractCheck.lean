/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFICore

/-!
# The contract check (PLAN.md, *Testing*)

`contractcheck OUT` reads the output of `core/fixtures/contracts.c` and
checks each runtime call against the model: counts against `incRefN` and
`decRef`, `lean_alloc_ctor`'s header and padding word against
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
  | ["ctor", tag, n, ssz, hdr, last] =>
    match hexVal tag, hexVal n, hexVal ssz, hexBytes hdr with
    | some tag, some n, some ssz, some hdr =>
      let sz := align8 (ctorSize n ssz)
      if hdr != hdrBytes ⟨1, sz, n, tag⟩ then some s!"ctor {tag} {n} {ssz}: header {hdr}"
      else if (ctorSize n ssz < sz) != (last != "-") then some s!"ctor {tag} {n} {ssz}: padding"
      else if last != "-" && hexBytes last != some (leBytes 8 0) then
        some s!"ctor {tag} {n} {ssz}: last word {last}"
      else none
    | _, _, _, _ => some s!"bad line {line}"
  | ["small", sz, cs] =>
    if hexVal sz == hexVal cs && (hexVal sz).isSome then none else some s!"small {sz}: m_cs_sz {cs}"
  | ["object", sz, cs] => if hexVal cs == some 0 then none else some s!"object {sz}: m_cs_sz {cs}"
  | [""] => none
  | _ => some s!"unparsed line {line}"

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: contractcheck OUT"; return 2
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let bad := lines.filterMap checkLine
  for b in bad do IO.eprintln s!"contractcheck: {b}"
  let n := (lines.filter (· != "")).length
  IO.println s!"contractcheck: {n} runtime calls, {bad.length} failures"
  return if bad.isEmpty && n > 0 then 0 else 1
