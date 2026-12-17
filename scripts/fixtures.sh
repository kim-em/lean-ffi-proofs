#!/usr/bin/env bash
# The runtime fixtures (PLAN.md, *Testing*): compile core/fixtures/Values.lean
# with the pinned `lean -c`, build it and core/fixtures/dump.c against the
# pinned toolchain's lean.h, link with the toolchain's leanc (its runtime,
# Init and Lean libraries), run the dumper, and check its dump with
# `fixturecheck`. Then check that `fixturecheck` rejects corrupted dumps.
#
# The host C compiler ($CC, default cc) compiles, with C17 and -DNDEBUG
# as externs are compiled. This is deliberate: the toolchain's bundled
# clang has no libc headers, and the C a downstream project compiles
# against lean.h is compiled by its own host compiler too. The layout
# facts checked (offsets, header bit-fields, sizes) are the x86-64 and
# AArch64 System V ABI's, which every supported compiler shares.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/core"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
cc=${CC:-cc}
work=$(mktemp -d -p /var/tmp lean-ffi-fixtures.XXXXXX); trap 'rm -rf "$work"' EXIT
(cd fixtures && TMPDIR="$work" "$tc/bin/lean" -c "$work/Values.c" Values.lean)
# The derived types: Values.lean's copy is the tests' (the instances are
# derived there), and the compiler allocates their constructors with the
# scalar-area sizes dump.c records (`note_scalars`, `8 * usize + ssize`).
block() { sed -n '/^-- BEGIN derived types$/,/^-- END derived types$/p' "$1"; }
cmp -s <(block fixtures/Values.lean) <(block tests/LeanFFICoreTests/DeriveTypes.lean) &&
  [ -n "$(block fixtures/Values.lean)" ] ||
  { echo "fixtures: the derived types in Values.lean and DeriveTypes.lean differ"; exit 1; }
for a in "0, 2, sizeof(size_t)*1 + 24" "1, 1, 4" "2, 0, sizeof(size_t)*1 + 5" "3, 0, 12" "0, 0, 1" "1, 2, 4"; do
  grep -qF "lean_alloc_ctor($a);" "$work/Values.c" ||
    { echo "fixtures: Values.c has no lean_alloc_ctor($a)"; exit 1; }
done
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -c fixtures/dump.c -o "$work/dump.o"
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -I"$tc/include" -c "$work/Values.c" -o "$work/Values.o"
"$tc/bin/leanc" "$work/dump.o" "$work/Values.o" -o "$work/dump"
"$work/dump" "$work" > "$work/dump.txt"
lake build fixturecheck >/dev/null
check=.lake/build/bin/fixturecheck
"$check" "$work/dump.txt"
# Self-test: each corruption must be reported.
python3 -I - "$work" <<'PY'
import sys
work = sys.argv[1]
lines = open(f"{work}/dump.txt").read().split("\n")
def mutate(name, fixture, f):
    out, cur, done = [], None, False
    for l in lines:
        if l.startswith("fixture"): cur = l.split()[1]
        if not done and l.startswith("obj") and cur == fixture:
            p = l.split(); p[4] = f(p[4]); l = " ".join(p); done = True
        out.append(l)
    assert done, fixture
    open(f"{work}/mut-{name}.txt", "w").write("\n".join(out))
mutate("payload", "str_utf8", lambda b: b[:-4] + "ff" + b[-2:])
mutate("size", "ba_bytes", lambda b: b[:16] + "05" + b[18:])
mutate("cssz", "opt_some_nat", lambda b: b[:8] + "1800" + b[12:])
mutate("pointer", "list_123", lambda b: b[:-2] + "02")
mutate("tag", "prod", lambda b: b[:14] + "01" + b[16:])
def nul(b):
    # str_ascii is "hello" with capacity 6: its NUL is byte 37, the last.
    assert b[74:76] == "00" and len(b) == 76, b
    return b[:74] + "01"
# The decoded string ignores the terminator, so only the byte relation
# (`ObjAt`) can reject this one.
mutate("nul", "str_ascii", nul)
def scalar(b):
    # derived_rec's `small` (200) is scalar byte 30, after the header and
    # two object fields: byte 54.
    assert b[108:110] == "c8", b
    return b[:108] + "c9" + b[110:]
mutate("scalar", "derived_rec", scalar)
mutate("rc-only", "ba_bytes", lambda b: "05" + b[2:])
PY
for m in payload size cssz pointer tag nul scalar; do
  if "$check" "$work/mut-$m.txt" >/dev/null 2>&1; then
    echo "fixtures self-test: the $m corruption was not reported"; exit 1
  fi
done
# The contract fixtures: runtime calls against the contracts.
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts.o"
"$tc/bin/leanc" "$work/contracts.o" -o "$work/contracts"
"$work/contracts" > "$work/contracts.txt"
lake build contractcheck >/dev/null
.lake/build/bin/contractcheck "$work/contracts.txt"
# A wrong count must be reported.
sed '0,/^inc 2 1 3$/s//inc 2 1 4/' "$work/contracts.txt" > "$work/contracts-mut.txt"
cmp -s "$work/contracts.txt" "$work/contracts-mut.txt" && { echo "contracts self-test: mutation not applied"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-mut.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a wrong count was not reported"; exit 1
fi
# A change to m_rc alone must not matter: representations never read it.
"$check" "$work/mut-rc-only.txt" >/dev/null || { echo "fixtures self-test: an m_rc change was reported"; exit 1; }
echo "fixtures self-test: corruptions reported, m_rc ignored"
