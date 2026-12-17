#!/usr/bin/env bash
# Everything CI runs (PLAN.md, *CI*), runnable locally:
# - `core` built alone, with its tests;
# - the axiom and forbidden-construct check on `core`'s library and tests,
#   and its self-test on the audit probe;
# - the source audit.
# The `c` package joins once its dependencies are published (STATUS.md).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/core"
lake build LeanFFICore LeanFFIDerive LeanFFICoreTests
if ! out=$(lake build Checks 2>&1); then
  echo "the axiom check failed"; grep -E "error" <<<"$out"; exit 1
fi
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
scripts/audit-selftest.sh
scripts/audit.sh
