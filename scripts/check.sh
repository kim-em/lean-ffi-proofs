#!/usr/bin/env bash
# Everything CI runs (PLAN.md, *CI*), runnable locally:
# - the package's manifest lists no packages (it has no dependencies, so
#   in particular no C one);
# - the library, the `deriving LeanRepr` handler and the tests;
# - the axiom and forbidden-construct check on the library and tests,
#   and its self-test on the audit probe;
# - the runtime fixtures;
# - the layout check of `Layout` against lean.h, per compiler, and its
#   self-test;
# - the source audit and its self-test.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
python3 -I scripts/no-dependencies.py .
python3 -I scripts/no-dependencies.py --self-test .
lake build LeanObjectModel LeanObjectModelDerive LeanObjectModelTests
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
lake build AuditProbe >/dev/null 2>&1 || { echo "AuditProbe failed to build"; exit 1; }
if out=$(lake build AuditProbeCheck 2>&1); then
  echo "self-test: the axiom check accepted the audit probe"; echo "$out"; exit 1
fi
for n in probeAxiom usesAxiom probeImplemented probeOpaque usesSorry privateImplemented privateUsesAxiom usesNative; do
  grep -q "AuditProbe.$n:" <<<"$out" || { echo "self-test: $n not reported"; echo "$out"; exit 1; }
done
echo "self-test: the axiom check rejects every probe"
scripts/fixtures.sh
scripts/layout-check.sh
scripts/audit-selftest.sh
scripts/audit.sh
