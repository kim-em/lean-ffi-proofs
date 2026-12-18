#!/usr/bin/env bash
# The milestone 1 fixtures' C, run (PLAN.md, milestone 1): compile
# the C files include_c froze (c/csrc/src/fnv1a.c and siphash13.c), each
# alone, and the driver c/fixtures/scalars.c, with the host C compiler ($CC,
# default cc) against the pinned toolchain's lean.h, with GNU C17 and
# -DNDEBUG; run it; and check its output with `scalarcheck`, which
# regenerates the inputs and the results in Lean and requires the same
# lines in the same order. Then check that `scalarcheck` rejects a wrong
# result, a missing line, an unknown line, a duplicated row in place of
# another, two swapped rows and an inserted blank row.
#
# GNU C17 is PLAN.md's header profile (*Header profile*), the header
# lock's (c/csrc/lean.json): in ISO modes the frontend rejects lean.h:155
# (an extra `;`, as -pedantic-errors does). Each fixture is compiled as its
# own translation unit, as include_c elaborates it, and linked with the
# driver, which declares their prototypes.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/c"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
cc=${CC:-cc}
work=$(mktemp -d -p /var/tmp lean-ffi-c-fixtures.XXXXXX); trap 'rm -rf "$work"' EXIT
for f in fnv1a siphash13; do
  TMPDIR="$work" "$cc" -std=gnu17 -DNDEBUG -O2 -Wall -Werror -I "$tc/include" -c "csrc/src/$f.c" -o "$work/$f.o"
done
TMPDIR="$work" "$cc" -std=gnu17 -DNDEBUG -O2 -Wall -Werror -c fixtures/scalars.c -o "$work/scalars.o"
TMPDIR="$work" "$cc" -o "$work/scalars" "$work/scalars.o" "$work/fnv1a.o" "$work/siphash13.o"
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
# The second line replaced by a copy of the first: same count, an input lost.
awk 'NR==1{first=$0} NR==2{print first; next} {print}' "$work/out.txt" > "$work/bad.txt"
reject "a duplicated row in place of another"
# Two rows swapped: the same multiset, in the wrong order.
awk 'NR==10{held=$0; next} NR==11{print; print held; next} {print}' "$work/out.txt" > "$work/bad.txt"
reject "two rows swapped"
{ cat "$work/out.txt"; echo "fnv2 0 0"; } > "$work/bad.txt"; reject "an unknown line"
awk 'NR==2{print ""} {print}' "$work/out.txt" > "$work/bad.txt"; reject "an inserted blank row"
echo "c-fixtures self-test: scalarcheck rejects every corruption"
