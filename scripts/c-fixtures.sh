#!/usr/bin/env bash
# The milestone 1 fixtures' C, run (PLAN.md, milestone 1): compile
# c/fixtures/scalars.c, which includes the C files include_c froze
# (c/csrc/src/fnv1a.c and siphash13.c), with the host C compiler ($CC,
# default cc) against the pinned toolchain's lean.h, with C17 (GNU) and
# -DNDEBUG as externs are compiled; run it; and check every result against
# the Lean definitions with `scalarcheck`. Then check that `scalarcheck`
# rejects a corrupted result, a missing line and an unknown line.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/c"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
cc=${CC:-cc}
work=$(mktemp -d -p /var/tmp lean-ffi-c-fixtures.XXXXXX); trap 'rm -rf "$work"' EXIT
"$cc" -std=gnu17 -DNDEBUG -O2 -Wall -Werror -I "$tc/include" -o "$work/scalars" fixtures/scalars.c
"$work/scalars" > "$work/out.txt"
lake build scalarcheck >/dev/null
check=.lake/build/bin/scalarcheck
"$check" "$work/out.txt"
# Self-tests: each corruption must be rejected.
reject() {
  if "$check" "$work/bad.txt" >/dev/null 2>&1; then echo "c-fixtures self-test: scalarcheck accepted $1"; exit 1; fi
}
# The last hex digit of the first siphash13 result, changed.
awk 'BEGIN{d=0} /^siphash13 / && !d {c=substr($5,length($5)); $5=substr($5,1,length($5)-1) (c=="0"?"1":"0"); d=1} {print}' \
  "$work/out.txt" > "$work/bad.txt"; reject "a wrong siphash13 result"
awk 'BEGIN{d=0} /^fnv1a / && !d {c=substr($3,length($3)); $3=substr($3,1,length($3)-1) (c=="0"?"1":"0"); d=1} {print}' \
  "$work/out.txt" > "$work/bad.txt"; reject "a wrong fnv1a result"
sed '$d' "$work/out.txt" > "$work/bad.txt"; reject "a missing line"
{ cat "$work/out.txt"; echo "fnv2 0 0"; } > "$work/bad.txt"; reject "an unknown line"
echo "c-fixtures self-test: scalarcheck rejects every corruption"
