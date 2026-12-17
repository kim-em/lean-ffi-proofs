/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.Fnv1a
import LeanFFIC.Fixtures.SipHash

/-!
# The fixtures' C against their Lean definitions

`scalarcheck FILE` reads the output of `c/fixtures/scalars.c` (the
fixtures' C, compiled by the host's C compiler) and checks each result
against `Fnv1a.fnv1aWord` and `SipHash.siphash13`, and that the file has
exactly the expected number of lines of each kind. Exit 0 when all agree,
1 otherwise (`scripts/c-fixtures.sh` also checks that it rejects a
corrupted file).
-/

open LeanFFIC.Fixtures

/-- A hexadecimal word, without prefix. -/
def parseHex (s : String) : Option UInt64 := do
  guard (0 < s.length && s.length ≤ 16)
  s.foldl (init := some 0) fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    some (a * 16 + d.toUInt64)

/-- The lines `scalars.c` prints: 9 edge words, 81 edge triples, and 1000
pseudo-random inputs of each. -/
def expectedFnv : Nat := 9 + 1000
def expectedSip : Nat := 81 + 1000

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: scalarcheck FILE"; return 2
  let lines := (← IO.FS.lines file).filter (· ≠ "")
  let mut fnv := 0
  let mut sip := 0
  let mut bad := 0
  for l in lines do
    match l.splitOn " " |>.map parseHex with
    | [_, some w, some h] =>
      if l.startsWith "fnv1a " then
        fnv := fnv + 1
        unless Fnv1a.fnv1aWord w == h do bad := bad + 1; IO.eprintln s!"disagrees: {l}"
      else bad := bad + 1; IO.eprintln s!"unknown line: {l}"
    | [_, some k0, some k1, some m, some h] =>
      if l.startsWith "siphash13 " then
        sip := sip + 1
        unless SipHash.siphash13 k0 k1 m == h do bad := bad + 1; IO.eprintln s!"disagrees: {l}"
      else bad := bad + 1; IO.eprintln s!"unknown line: {l}"
    | _ => bad := bad + 1; IO.eprintln s!"unparsed line: {l}"
  unless fnv == expectedFnv && sip == expectedSip do
    bad := bad + 1
    IO.eprintln s!"expected {expectedFnv} fnv1a and {expectedSip} siphash13 lines, got {fnv} and {sip}"
  if bad == 0 then
    IO.println s!"scalarcheck: {fnv} fnv1a and {sip} siphash13 results agree with the Lean definitions"
    return 0
  else
    IO.eprintln s!"scalarcheck: {bad} failures"
    return 1
