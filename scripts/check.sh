#!/usr/bin/env bash
# Everything CI runs (PLAN.md, *CI*), runnable locally:
# - `core` built alone, with its tests;
# - the axiom and forbidden-construct check on `core`'s library and tests,
#   and its self-test on the audit probe;
# - the `c` package: the header lock's replay and its self-test, the
#   library and its tests (the frozen ASTs), the axiom check on them, and
#   the fixtures' C run against the Lean definitions;
# - the source audit.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/core"
lake build LeanFFICore LeanFFIDerive LeanFFICoreTests
# The axiom check runs when CheckAxioms.lean elaborates. `lake build Checks`
# prints nothing when the artifact cache already holds that module, so
# elaborate it directly, every time (its imports still come from the build).
lake build Checks >/dev/null 2>&1 || true
chk_tmp=$(mktemp -d -p /var/tmp lean-ffi-check.XXXXXX)
if ! out=$(TMPDIR="$chk_tmp" lake lean checks/CheckAxioms.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "the axiom check failed"; grep -E "error" <<<"$out"; exit 1
fi
rm -rf "$chk_tmp"
grep -o "check-axioms: .*" <<<"$out" || { echo "the axiom check printed no summary"; exit 1; }
lake build AuditProbe >/dev/null 2>&1 || { echo "AuditProbe failed to build"; exit 1; }
if out=$(lake build AuditProbeCheck 2>&1); then
  echo "self-test: the axiom check accepted the audit probe"; echo "$out"; exit 1
fi
for n in probeAxiom usesAxiom probeImplemented probeOpaque usesSorry privateImplemented privateUsesAxiom usesNative; do
  grep -q "AuditProbe.$n:" <<<"$out" || { echo "self-test: $n not reported"; echo "$out"; exit 1; }
done
echo "self-test: the axiom check rejects every probe"
cd "$root"
scripts/fixtures.sh
# CI runs the `c` package in its own job, on the host whose C library
# headers the header lock records (.github/workflows/ci.yml), and sets
# LEANFFI_SKIP_C=1 here.
if [ "${LEANFFI_SKIP_C:-0}" != 1 ]; then scripts/check-c.sh; fi
scripts/audit-selftest.sh
scripts/audit.sh
