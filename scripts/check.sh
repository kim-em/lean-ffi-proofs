#!/usr/bin/env bash
# Everything CI runs (PLAN.md, *CI*), runnable locally:
# - the package's manifest lists no packages (it has no dependencies, so
#   in particular no C one);
# - docs/TRUST.md's coverage of the library's definitions, and its
#   self-test;
# - the OPSPLIT 3 relations' copies of the legacy ones (docs/TRUST.md,
#   *Copied relations*), and its self-test;
# - the library, the `deriving LeanRepr` handler and the tests;
# - what trusted definitions use (docs/TRUST.md, the coverage check), from
#   a dump of the built library, with its self-test and the dump's on its
#   probe;
# - the axiom and forbidden-construct check on the library and tests,
#   and its self-test on the audit probe;
# - the compiled-chain check of the gcd row's Newton division (the
#   constants it reaches run their Lean definitions, but for the row's
#   allowlist of primitives), and its self-test on planted constants;
# - the agreement of the RC predicates with Lean's own RC model
#   (`rcagree`), and its self-test on mutated package primitives;
# - the runtime fixtures;
# - the layout check of `Layout` against lean.h, per compiler, and its
#   self-test;
# - the codegen check behind the m_rc premise (docs/TRUST.md): lean.h's
#   plain m_rc accesses against relaxed atomics, per compiler and target,
#   and its self-test;
# - the source audit and its self-test;
# - the runtime source audit of the trusted sources' citations (the
#   grammars and the rows of docs/TRUST.md citing the runtime) against the
#   pinned Lean commit (`LOM_LEAN4_SRC`, README.md), and its self-test;
#   `LOM_AUDIT_OPTOUT=1` skips it and says so on the last line.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
python3 -I scripts/no-dependencies.py .
python3 -I scripts/no-dependencies.py --self-test .
python3 -I scripts/trust-coverage.py .
python3 -I scripts/trust-coverage.py --self-test .
python3 -I scripts/check_copies.py .
out=$(python3 -I scripts/check_copies.py --self-test .) || { echo "$out"; exit 1; }
grep -E '^self-test: (check_copies|the port check) rejects' <<<"$out" | grep -c . | grep -qx 2 ||
  { echo "$out"; echo "check-copies: a self-test summary is missing"; exit 1; }
grep -E '^self-test: (check_copies|the port check) rejects' <<<"$out"
lake build LeanObjectModel LeanObjectModelDerive LeanObjectModelTests LeanObjectModelVerif
# What trusted definitions use (docs/TRUST.md, the coverage check): dump
# the built library's uses and check them, with the check's self-test, and
# check the dump itself on its probe (probe/TrustDepsProbe.lean).
lake build TrustDepsProbe
dep_tmp=$(mktemp -d -p /var/tmp lean-object-model-deps.XXXXXX)
trap 'rm -rf "$dep_tmp"' EXIT
dep_fail() { echo "$1"; exit 1; }
verif_mods=$(cd verif && find LeanObjectModelVerif -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort)
TMPDIR="$dep_tmp" lake env lean --run tools/TrustDeps.lean LeanObjectModel $verif_mods >"$dep_tmp/deps.txt" ||
  dep_fail "the dependency dump failed"
python3 -I scripts/trust-coverage.py --deps "$dep_tmp/deps.txt" . || dep_fail "the dependency check failed"
python3 -I scripts/trust-coverage.py --deps-self-test "$dep_tmp/deps.txt" . ||
  dep_fail "the dependency check's self-test failed"
TMPDIR="$dep_tmp" lake env lean --run tools/TrustDeps.lean --also TrustDepsProbe TrustDepsProbe \
  >"$dep_tmp/probe.txt" || dep_fail "the dependency dump of its probe failed"
p=TrustDepsProbe t=$'\t'
holder=$(grep -n '^structure Holder ' probe/TrustDepsProbe.lean | cut -d: -f1) || holder=
[ -n "$holder" ] || dep_fail "self-test: probe/TrustDepsProbe.lean declares no structure Holder"
# lines the dump must hold: uses, a constructor's owner, the kinds and the instances' records
for e in "R$t$p.InValue$t$p.Used" "R$t$p.InType$t$p.Used" "R$t$p.InProp$t$p.Used" \
  "R$t$p.ViaCtor$t$p.Used" "R$t$p.ViaCtor$t$p.Holder.mk" "R$t$p.Holder.mk$t$p.Used" \
  "R$t$p.decP$t$p.P" "R$t$p.instDecidableEqColor$t$p.Color" "R$t$p.beqHolder$t$p.Holder" \
  "R$t$p.EvenM$t$p.OddM" "R$t$p.OddM$t$p.EvenM" "R$t$p.ViaMatch$t$p.ViaMatch.match_1" \
  "C$t$p.Holder.mk${t}probe/TrustDepsProbe.lean$t$holder${t}ctor$t$p.Holder" \
  "I$t$p.decP${t}Decidable$t$p.P" "I$t$p.beqHolder${t}BEq$t$p.Holder" \
  "I$t$p.instDecidableEqColor${t}DecidableEq$t$p.Color" "R$t$p.HelpMut$t$p.DecMut" \
  "R$t$p.posUsed$t$p.Used" "R$t$p.posUsed$t$p.PosC" "R$t$p.Scoped.scopedPos$t$p.Used" \
  "R$t$p.HelpWf$t$p.DecWf._mutual" "R$t$p.DecWf._mutual$t$p.Used" "R$t$p.locPos$t$p.Used"; do
  grep -qxF "$e" "$dep_tmp/probe.txt" || dep_fail "self-test: the dependency dump lacks the line $e"
done
for e in "$p.decP:decidable" "$p.instDecidableEqColor:decidable" "$p.beqHolder:def" "$p.ViaMatch.match_1:matcher" \
  "$p.InProof:def" "$p.DecMut:decidable" "$p.posUsed:propinst" "$p.Scoped.scopedPos:propinst" \
  "$p.DecWf._mutual:def" "$p.locPos:propinst"; do
  grep -qP "^C\t\Q${e%:*}\E\t[^\t]*\t[^\t]*\t${e##*:}\t" "$dep_tmp/probe.txt" ||
    dep_fail "self-test: the dependency dump does not give ${e%:*} the kind ${e##*:}"
done
grep -qP "^C\t\Q$p.DecWf._mutual\E\t.*\tdef\t\Q$p.DecWf\E$" "$dep_tmp/probe.txt" ||
  dep_fail "self-test: the dependency dump does not give $p.DecWf._mutual the owner $p.DecWf"
# uses the dump must not hold: a proof's, a Decidable instance's value's and its mutual sibling's
for e in "^R$t$p.InProof$t" "^R$t$p.decP$t$p.Used$" "^R$t$p.DecMut$t$p.HelpMut$"; do
  st=0; grep -q "$e" "$dep_tmp/probe.txt" || st=$?
  [ "$st" = 1 ] || dep_fail "self-test: the dependency dump has a use matching $e, or grep failed ($st)"
done
rm -rf "$dep_tmp"
trap - EXIT
echo "self-test: the dependency dump counts a value's, a type's, a proposition's and a constructor's uses, a Decidable instance's type's, a Prop-valued instance's type's (a scoped or local one's included), a mutual block's and a well-founded block's worker's, marks Decidable instances, Prop-valued instances and matchers, and records instances; not a proof's, a Decidable instance's value's or its mutual sibling's"
# The axiom check runs when CheckAxioms.lean elaborates. `lake build Checks`
# prints nothing when the artifact cache already holds that module, so
# elaborate it directly, every time (its imports still come from the build).
lake build Checks >/dev/null 2>&1 || true
chk_tmp=$(mktemp -d -p /var/tmp lean-object-model-check.XXXXXX)
if ! out=$(TMPDIR="$chk_tmp" lake lean checks/CheckAxioms.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "the axiom check failed"; grep -E "error" <<<"$out"; exit 1
fi
rm -rf "$chk_tmp"
grep -o "check-axioms: .*" <<<"$out" || { echo "the axiom check printed no summary"; exit 1; }
# the copies (verif/): all six modules, by path
grep -q "check-axioms: [0-9]* constants in 6 modules checked under \[LeanObjectModelVerif\], 0 failures" <<<"$out" ||
  { echo "the axiom check did not check the 6 copied modules"; exit 1; }
lake build AuditProbe >/dev/null 2>&1 || { echo "AuditProbe failed to build"; exit 1; }
if out=$(lake build AuditProbeCheck 2>&1); then
  echo "self-test: the axiom check accepted the audit probe"; echo "$out"; exit 1
fi
for n in probeAxiom usesAxiom probeImplemented probeOpaque usesSorry privateImplemented privateUsesAxiom usesNative; do
  grep -q "AuditProbe.$n:" <<<"$out" || { echo "self-test: $n not reported"; echo "$out"; exit 1; }
done
echo "self-test: the axiom check rejects every probe"
# The compiled-chain check (docs/TRUST.md's gcd row) reads the row's
# allowlist, so elaborate it directly, every time, as the axiom check.
chk_tmp=$(mktemp -d -p /var/tmp lean-object-model-check.XXXXXX)
if ! out=$(TMPDIR="$chk_tmp" lake lean checks/CheckChain.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "the compiled-chain check failed"; echo "$out"; exit 1
fi
rm -rf "$chk_tmp"
grep -o "compiled-chain: .*, 0 failures" <<<"$out" | grep -c . | grep -qx 1 ||
  { echo "the compiled-chain check printed no passing summary"; echo "$out"; exit 1; }
grep -o "compiled-chain: .*" <<<"$out"
# the closure's size, as the gcd row records it: the reached and flagged
# totals, and each allowlist group's size in order
counts=$(grep -o "the walk reaches [0-9]* constants and flags [0-9]*: [^.]*\." docs/TRUST.md) ||
  { echo "docs/TRUST.md records no compiled-chain counts"; exit 1; }
[ "$(grep -c . <<<"$counts")" = 1 ] || { echo "docs/TRUST.md records the compiled-chain counts twice"; exit 1; }
nreach=$(sed 's/^the walk reaches \([0-9]*\) constants.*/\1/' <<<"$counts")
nflag=$(sed 's/^.* and flags \([0-9]*\): .*/\1/' <<<"$counts")
groups=$(sed 's/^[^:]*: //' <<<"$counts" | grep -o '[0-9][0-9]*' | paste -sd, | sed 's/,/, /g')
grep -q "compiled-chain: $nreach constants reached from .*, $nflag flagged (" <<<"$out" ||
  { echo "the compiled-chain totals differ from docs/TRUST.md's ($nreach reached, $nflag flagged)"; exit 1; }
grep -qF "compiled-chain: docs/TRUST.md's allowlist groups have $groups names" <<<"$out" ||
  { echo "the compiled-chain group sizes differ from docs/TRUST.md's ($groups)"; exit 1; }
chk_tmp=$(mktemp -d -p /var/tmp lean-object-model-check.XXXXXX)
if out=$(TMPDIR="$chk_tmp" lake lean probe/ChainProbe.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "self-test: the compiled-chain check accepted its probe"; echo "$out"; exit 1
fi
rm -rf "$chk_tmp"
for e in \
  "ChainProbe.planted: @\[implemented_by ChainProbe.plantedImpl\] (via [^)]*), reached from \[ChainProbe.viaPlanted\]" \
  "ChainProbe.unlisted: @\[extern\] (via [^)]*), reached from \[ChainProbe.viaUnlisted\]" \
  "ChainProbe.replaced: @\[csimp\] ChainProbe.replaced_eq (to ChainProbe.csimpTarget) (via [^)]*), reached from \[ChainProbe.viaReplaced\]" \
  "ChainProbe.viaCsimpExtern: @\[extern\] (via [^)]*), reached from \[ChainProbe.viaReplaced\]" \
  "ChainProbe.swapped: @\[implemented_by ChainProbe.swappedImpl\] (via [^)]*), reached from \[ChainProbe.viaSwapped\]" \
  "ChainProbe.viaImplExtern: @\[extern\] (via [^)]*), reached from \[ChainProbe.viaSwapped\]" \
  "ChainProbe.viaPartialExtern: @\[extern\] (via [^)]*ChainProbe.loopy[^)]*), reached from \[ChainProbe.viaPartial\]" \
  "Int.decLt: @\[extern\] (via Int.rec[^)]*), reached from \[ChainProbe.viaLowering\]" \
  "ChainProbe.viaBodyExtern: @\[extern\] (via ChainProbe.both[^)]*), reached from \[ChainProbe.viaBoth\]" \
  "ChainProbe.probeAxiom: an axiom: no definition to run (via [^)]*), reached from \[ChainProbe.viaAxiom\]" \
  "ChainProbe.csimpTarget: on the allowlist (inline) but not a flagged constant" \
  "probe/ChainProbe.lean: 0 lines hold the marker" \
  "probe/chain-allow/two-markers.txt: 2 lines hold the marker" \
  "probe/chain-allow/no-brace.txt: no closing brace ends the allowlist" \
  "probe/chain-allow/no-label.txt: allowlist group .* is not one label" \
  "probe/chain-allow/bad-entry.txt: allowlist entry .Nat.sub. is not one name in backticks" \
  "the allowlist (probe/chain-allow/twice.txt) names a constant twice" \
  "Lean.Runtime.Big.pow2: @\[csimp\] pow2_eq (to pow2Again) is not declared in an imported module"; do
  grep -q "compiled-chain: $e" <<<"$out" || { echo "self-test: the compiled-chain check did not report: $e"; echo "$out"; exit 1; }
done
# each planted root fails exactly on its plants (a replaced constant and the
# extern its replacement, or a csimp source's own body, reaches; the Int
# match's three lowered calls); the erased mentions pass
for rk in viaPlanted:1 viaUnlisted:1 viaReplaced:2 viaAxiom:1 viaSwapped:2 viaPartial:1 viaLowering:3 viaBoth:2; do
  r=${rk%%:*} k=${rk##*:}
  grep -q "reached from \[ChainProbe.$r\], [0-9]* flagged (.*), $k failures" <<<"$out" ||
    { echo "self-test: the $r run did not fail exactly $k times"; echo "$out"; exit 1; }
done
for r in viaProof viaType; do
  grep -q "reached from \[ChainProbe.$r\], [0-9]* flagged (.*), 0 failures" <<<"$out" ||
    { echo "self-test: the compiled-chain check reached an erased constant ($r)"; echo "$out"; exit 1; }
done
echo "self-test: the compiled-chain check rejects every plant"
bash scripts/verif-axiom-selftest.sh
lake build rcagree
lake exe rcagree
nmut=0
mutations=$(lake exe rcagree --list-mutations)
for m in cold-sticky mt-dec inc-wrap del-skip del-dedup del-reach mark-shallow mark-keep per-nonzero mark-extra mark-inline mark-stuck; do
  grep -q "^$m " <<<"$mutations" || { echo "self-test: rcagree lists no mutation $m"; exit 1; }
done
while read -r m steps; do
  if out=$(lake exe rcagree --mutate "$m"); then
    echo "self-test: rcagree accepted the mutation $m"; exit 1
  fi
  # each witness's disagreement, named here independently of the executable
  case $m in
    cold-sticky) want="node 0 count -1610612735, the model -1610612736" ;;
    mt-dec) want="node 0 count -4, the model -2" ;;
    inc-wrap) want="node 0 count -2147483644, the model -2147418112" ;;
    del-skip) want="node 1 count 2, the model 1" ;;
    del-dedup) want="node 1 count 3, the model 1" ;;
    del-reach) want="the package frees \[0, 1, 2\], the model \[0\]" ;;
    mark-shallow) want="node 1 count 1, the model -1" ;;
    mark-keep) want="node 0 count 2147483647, the model -1879048192" ;;
    per-nonzero) want="node 0 count 1, the model 0" ;;
    mark-extra) want="the package marks the addresses \[4096, 4104\], the model \[4096\]" ;;
    mark-inline) want="node 17 count 1, the model -1" ;;
    mark-stuck) want="node 0 count -2147418112, the model -1879048192" ;;
    *) echo "self-test: no witness for the mutation $m"; exit 1 ;;
  esac
  grep -q "^witness: $m detected: .*$want" <<<"$out" ||
    { echo "self-test: the witness of the mutation $m did not detect it"; echo "$out"; exit 1; }
  grep -Eq "^lean: step [0-9]+ RCAgree\.Step\.($steps) " <<<"$out" ||
    { echo "self-test: the mutation $m disagreed with the model on no $steps step"; echo "$out"; exit 1; }
  nmut=$((nmut + 1))
done <<<"$mutations"
echo "self-test: rcagree reports a disagreement with Lean's RC model for each of $nmut mutations, on its witness and on generated steps"
scripts/fixtures.sh
scripts/closures.sh
scripts/layout-check.sh
scripts/rc-codegen-check.sh
scripts/audit-selftest.sh
scripts/audit.sh
if [ "${LOM_AUDIT_OPTOUT:-}" = 1 ]; then
  python3 -I scripts/runtime_audit.py .
else
  ra_tmp=$(mktemp -d -p /var/tmp lean-object-model-runtime-audit.XXXXXX)
  if ! out=$(TMPDIR="$ra_tmp" python3 -I scripts/runtime_audit.py --self-test .); then
    rm -rf "$ra_tmp"; echo "$out"; exit 1
  fi
  rm -rf "$ra_tmp"
  tail -n 1 <<<"$out"
  python3 -I scripts/runtime_audit.py .
fi
if [ "${LOM_AUDIT_OPTOUT:-}" = 1 ]; then
  echo "check.sh: OK with the runtime audit OPTED OUT: not merge evidence for a change to scripts/runtime_audit.pins, LeanObjectModel/DecGrammar.lean, LeanObjectModel/GcdGrammar.lean, LeanObjectModel/OwnDel.lean or a row of docs/TRUST.md citing the runtime"
fi
