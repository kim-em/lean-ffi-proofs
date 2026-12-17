#!/usr/bin/env bash
# The runtime fixtures (PLAN.md, *Testing*): build core/fixtures/dump.c
# against the pinned toolchain's lean.h and runtime (the host C compiler
# compiles, with C17 and -DNDEBUG as externs are; the toolchain's leanc
# links), run it, and check its dump with `fixturecheck`. Then check that
# `fixturecheck` rejects corrupted dumps.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/core"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
cc=${CC:-cc}
work=$(mktemp -d -p /var/tmp lean-ffi-fixtures.XXXXXX); trap 'rm -rf "$work"' EXIT
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -c fixtures/dump.c -o "$work/dump.o"
"$tc/bin/leanc" "$work/dump.o" -o "$work/dump"
"$work/dump" > "$work/dump.txt"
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
mutate("rc-only", "ba_bytes", lambda b: "05" + b[2:])
PY
for m in payload size cssz pointer tag; do
  if "$check" "$work/mut-$m.txt" >/dev/null 2>&1; then
    echo "fixtures self-test: the $m corruption was not reported"; exit 1
  fi
done
# A change to m_rc alone must not matter: representations never read it.
"$check" "$work/mut-rc-only.txt" >/dev/null || { echo "fixtures self-test: an m_rc change was reported"; exit 1; }
echo "fixtures self-test: corruptions reported, m_rc ignored"
