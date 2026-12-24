#!/usr/bin/env bash
# Self-test of the axiom check's reach into the copies of lean4's
# big-number proofs (verif/, the `LeanObjectModelVerif` library): the
# check finds the copies by module path, not by namespace (they declare
# into `Lean.Runtime.Big` and `ByteArray`), so an axiom planted in a copy,
# in its own namespace, must be reported. Builds a scratch package holding
# this package's lakefile.toml, the axiom check and the copy of Basic.lean
# with the plant appended, and runs `#check_axioms_under
# LeanObjectModelVerif` there, which must fail naming both planted
# declarations. A throwaway build: outside the artifact cache.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
d=$(mktemp -d -p /var/tmp verif-axiom-selftest.XXXXXX)
trap 'rm -rf "$d"' EXIT
src=verif/LeanObjectModelVerif/Init/Data/Nat/Big/Basic.lean
mkdir -p "$d/tools" "$d/checks" "$d/$(dirname "$src")" "$d/tmp"
cp lakefile.toml lake-manifest.json lean-toolchain "$d/"
cp tools/AxiomCheck.lean "$d/tools/"
cp "$src" "$d/$src"
cat >> "$d/$src" <<'EOF'

namespace Lean.Runtime.Big

public axiom plantedAxiom : False

public theorem usesPlanted : 1 = 2 := plantedAxiom.elim

end Lean.Runtime.Big
EOF
cat > "$d/checks/PortProbe.lean" <<'EOF'
import LeanObjectModelVerif.Init.Data.Nat.Big.Basic
import AxiomCheck

#check_axioms_under LeanObjectModelVerif
EOF
cd "$d"
if out=$(LAKE_ARTIFACT_CACHE=false TMPDIR="$d/tmp" lake lean checks/PortProbe.lean 2>&1); then
  echo "self-test: the axiom check accepted an axiom planted in a copy"; echo "$out"; exit 1
fi
for want in "Lean.Runtime.Big.plantedAxiom: an axiom, in LeanObjectModelVerif.Init.Data.Nat.Big.Basic" \
            "Lean.Runtime.Big.usesPlanted: depends on the axiom Lean.Runtime.Big.plantedAxiom"; do
  grep -qF "$want" <<<"$out" || { echo "self-test: not reported: $want"; echo "$out"; exit 1; }
done
echo "self-test: the axiom check reports an axiom planted in a copy (verif/), in its namespace"
