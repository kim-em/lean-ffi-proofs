#!/usr/bin/env bash
# The `c` package's part of scripts/check.sh (PLAN.md, *CI*):
# - the header lock (PLAN.md, *The packages*, `c`, *Header lock*): the
#   local binding of the manifest's machine root, the replay of every
#   expected record (`lean-cfront-embed check`), and its self-test (a
#   record whose hash of lean.h is changed is reported, and refused by
#   include_c);
# - the library and its tests, whose build checks the frozen ASTs;
# - the axiom check of `LeanFFIC` and `LeanFFICTests`;
# - the fixtures' C, run against the Lean definitions (scripts/c-fixtures.sh).
#
# The manifest's root `usr` is the host's C library headers, bound by
# c/csrc/lean.local.json, which is not checked in: written here, to
# $LEANFFI_C_USR_INCLUDE (default /usr/include), unless it exists. The
# records hash those headers, so another host's headers are a drift,
# reported naming the file.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/c"
binding=csrc/lean.local.json
if [ ! -e "$binding" ]; then
  usr=${LEANFFI_C_USR_INCLUDE:-/usr/include}
  printf '{"format":"cfrontend/roots","version":1,"roots":{"usr":"%s"}}\n' "$usr" > "$binding"
fi
lake build lean-cfront-embed >/dev/null
embed=.lake/packages/LeanCFrontend/.lake/build/bin/lean-cfront-embed
sysroot=$(lake env printenv LEAN_SYSROOT)
# `check` reports a drift on the standard error, and still exits 0 (its
# digest, Lake's trace of the records, then differs): fail on either.
lock_err=$(mktemp -p /var/tmp lean-ffi-c-lock-err.XXXXXX)
if ! digest=$("$embed" check --sysroot "$sysroot" csrc/lean.json 2>"$lock_err") || [ -s "$lock_err" ]; then
  echo "header lock: the records of c/csrc/lean.json do not replay"; cat "$lock_err"; rm -f "$lock_err"; exit 1
fi
rm -f "$lock_err"
echo "header lock: $(ls csrc/lean.records | wc -l) records replay ($digest)"
# Self-test, on a copy of the lock whose record of fnv1a.c has a different
# hash of lean.h: `check` reports the drift, naming lean.h, and prints a
# different digest (so Lake rebuilds the modules that use include_c), and
# include_c refuses the record, naming lean.h.
work=$(mktemp -d -p /var/tmp lean-ffi-c-lock.XXXXXX); trap 'rm -rf "$work"' EXIT
cp -r csrc "$work/csrc"
python3 -I - "$work/csrc/lean.records/fnv1a.c.json" <<'PY'
import re, sys
p = sys.argv[1]
s = open(p).read()
t = re.sub(r'("read":"lean/lean/lean.h","sha256":")([0-9a-f])',
           lambda m: m.group(1) + ("1" if m.group(2) == "0" else "0"), s, count=1)
assert t != s, "no lean.h read in the record"
open(p, "w").write(t)
PY
bad_digest=$(cd "$work" && "$root/c/$embed" check --sysroot "$sysroot" csrc/lean.json 2>"$work/check.err")
grep -q "fnv1a.c.json: lean/lean/lean.h: the file's bytes differ" "$work/check.err" && [ "$bad_digest" != "$digest" ] ||
  { echo "header lock self-test: check did not report a changed hash of lean.h"; cat "$work/check.err"; exit 1; }
printf 'import LeanCFrontendEmbed\nnoncomputable def u : LeanCFrontend.Embed.Included := include_c "fnv1a.c" using "csrc/lean.json"\n' > "$work/T.lean"
mkdir "$work/tmp"
if out=$(TMPDIR="$work/tmp" lake lean "$work/T.lean" 2>&1); then
  echo "header lock self-test: include_c accepted a changed hash of lean.h"; exit 1
fi
grep -q "include_c: .*lean/lean/lean.h: the file's bytes differ from the expected record" <<<"$out" ||
  { echo "header lock self-test: include_c failed, but not on lean.h's drift"; echo "$out"; exit 1; }
echo "header lock self-test: check reports, and include_c refuses, a changed hash of lean.h"
lake build LeanFFIC LeanFFICTests
lake build CChecks >/dev/null 2>&1 || true
chk_tmp=$(mktemp -d -p /var/tmp lean-ffi-check-c.XXXXXX)
if ! out=$(TMPDIR="$chk_tmp" lake lean checks/CheckAxiomsC.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "the axiom check of c failed"; grep -E "error" <<<"$out"; exit 1
fi
rm -rf "$chk_tmp"
grep -o "check-axioms: .*" <<<"$out" || { echo "the axiom check of c printed no summary"; exit 1; }
cd "$root"
scripts/c-fixtures.sh
