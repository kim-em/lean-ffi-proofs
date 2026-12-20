/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanObjectModelTests.RCAgree

/-!
# `rcagree`: the RC predicates against Lean's own RC model

`rcagree [--cases N] [--seed S] [--mutate NAME]` runs the differential
check of `LeanObjectModelTests.RCAgree` on `N` generated cases (default
4000) and prints what they exercised. Without `--mutate` it fails on any
disagreement, and if some feature (frees, sharing, cycles, saturation,
sticky counts, borrowed calls ...) was never exercised. With
`--mutate NAME` the package side runs a mutated primitive: its witness
(`RCAgree.witness`) must give the disagreement it is built for, and the
run must fail with a disagreement with Lean's model (`lean:`) on a step of
the kinds `--list-mutations` gives for it, which `scripts/check.sh`
checks for each.
-/

open RCAgree

def parseArgs : List String → Option (Nat × UInt64 × Option String)
  | [] => some (4000, 0x9E3779B97F4A7C15, none)
  | "--cases" :: n :: rest => do let (_, s, m) ← parseArgs rest; pure (← n.toNat?, s, m)
  | "--seed" :: n :: rest => do let (c, _, m) ← parseArgs rest; pure (c, (← n.toNat?).toUInt64, m)
  | "--mutate" :: n :: rest => do let (c, s, _) ← parseArgs rest; pure (c, s, some n)
  | _ => none

def main (args : List String) : IO UInt32 := do
  if args == ["--list-mutations"] then
    for (n, _, steps) in Mutation.all do IO.println s!"{n} {steps}"
    return 0
  let some (cases, seed, mname) := parseArgs args
    | IO.eprintln "usage: rcagree [--cases N] [--seed S] [--mutate NAME] | --list-mutations"
      return 2
  let m ← match mname with
    | none => pure Mutation.none
    | some n => match Mutation.all.lookup n with
      | some (m, _) => pure m
      | none => do IO.eprintln s!"rcagree: no mutation {n}"; return 2
  -- the witnesses: unmutated, each agrees; mutated, the mutation's own
  -- gives the disagreement it is built for
  if m == .none then
    for (n, w, _) in Mutation.all do
      for e in runWitness .none w do
        IO.println s!"witness {n}: {e}"
        return 1
  else
    let want := (witness m).2.2
    match (runWitness m m).find? fun e => (e.splitOn want).length > 1 with
    | some e => IO.println s!"witness: {mname.getD ""} detected: {e}"
    | none => IO.println s!"witness: {mname.getD ""} not detected ({want})"
  let (cov, errs) := runAll m (if seed == 0 then 1 else seed) cases
  for e in errs do IO.println e
  let summary := ", ".intercalate (cov.fields.map fun (k, v) => s!"{v} {k}")
  IO.println s!"rcagree{(mname.map (s!" --mutate " ++ ·)).getD ""}: {summary}"
  unless errs.isEmpty do
    IO.println s!"rcagree: {errs.length} disagreement(s) or predicate failure(s)"
    return 1
  let unexercised := cov.fields.filter (·.2 == 0)
  unless unexercised.isEmpty do
    IO.println s!"rcagree: never exercised: {unexercised.map (·.1)}"
    return 1
  IO.println "rcagree: the package's RC steps agree with Lean's RC model"
  return 0
