/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFIC.Fixtures.Fnv1a
import LeanFFIC.Fixtures.SipHash

/-!
# The fixtures' C against their Lean definitions

`scalarcheck FILE` reads the output of `c/fixtures/scalars.c` (the
fixtures' C, compiled by the host's C compiler) and checks it line by line
against `expected`, which generates the same inputs, in the same order,
as `scalars.c` (the edge words, the edge triples, then splitmix64 from the
same seed), with the results of `Fnv1a.fnv1aWord` and
`SipHash.siphash13`. So the inputs are checked as well as the results: a
driver that repeats or drops inputs fails. Exit 0 when the file is
exactly `expected`, 1 otherwise (`scripts/c-fixtures.sh` also checks that
it rejects corrupted files).
-/

open LeanFFIC.Fixtures

/-- Lower-case hexadecimal, without prefix or leading zeros, as C's
`PRIx64` prints. -/
def hex (w : UInt64) : String := String.ofList (Nat.toDigits 16 w.toNat)

/-- The edge inputs of `scalars.c`. -/
def edges : List UInt64 :=
  [0, 1, 0xff, 0x100, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff,
   0x0706050403020100, 0x6161616161616161]

/-- One step of splitmix64, as `lffi_splitmix64`: the new state and the
output. -/
def splitmix64 (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

def fnvLine (w : UInt64) : String := s!"fnv1a {hex w} {hex (Fnv1a.fnv1aWord w)}"

def sipLine (k0 k1 m : UInt64) : String :=
  s!"siphash13 {hex k0} {hex k1} {hex m} {hex (SipHash.siphash13 k0 k1 m)}"

/-- The lines `scalars.c` must print. -/
def expected : Array String := Id.run do
  let mut out := edges.toArray.map fnvLine
  let n := edges.length
  for i in [0:n] do
    for j in [0:n] do
      out := out.push (sipLine edges[i]! edges[j]! edges[(i + j) % n]!)
  let mut s : UInt64 := 0x6c66666932303236
  for _ in [0:1000] do
    let (s1, a) := splitmix64 s
    let (s2, b) := splitmix64 s1
    let (s3, c) := splitmix64 s2
    s := s3
    out := out.push (fnvLine a)
    out := out.push (sipLine a b c)
  return out

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: scalarcheck FILE"; return 2
  let lines := (← IO.FS.lines file).filter (· ≠ "")
  let exp := expected
  let mut bad := 0
  for i in [0:max lines.size exp.size] do
    match lines[i]?, exp[i]? with
    | some l, some e =>
      unless l == e do
        bad := bad + 1
        let sameInputs := (l.splitOn " ").dropLast == (e.splitOn " ").dropLast
        IO.eprintln s!"line {i + 1}: {if sameInputs then "result disagrees" else "unexpected input"}: {l} (expected {e})"
    | some l, none => bad := bad + 1; IO.eprintln s!"line {i + 1}: extra line: {l}"
    | none, some e => bad := bad + 1; IO.eprintln s!"line {i + 1}: missing line: {e}"
    | none, none => pure ()
  if bad == 0 then
    let fnv := (exp.filter (·.startsWith "fnv1a ")).size
    IO.println s!"scalarcheck: {fnv} fnv1a and {exp.size - fnv} siphash13 results, on the expected inputs, agree with the Lean definitions"
    return 0
  else
    IO.eprintln s!"scalarcheck: {bad} failures"
    return 1
