#!/usr/bin/env bash
# The `c` package's part of scripts/check.sh (PLAN.md, *CI*):
# - the header lock (PLAN.md, *The packages*, `c`, *Header lock*): the
#   local binding of the manifest's machine root, the replay of every
#   expected record (`lean-cfront-embed check`), and its self-test (one
#   changed byte of a C library header, the records unchanged, is reported
#   by `check` and fails the incremental build of the built library);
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
lake build LeanFFIC LeanFFICTests
# Self-test of the lock, with the records unchanged: rebind the root `usr`
# to a scratch tree holding a copy of every C library header the records
# find, and then the same tree with one byte of `stdint.h` changed. With
# the copy, `check` prints the same digest and the built library is still
# up to date; with the changed byte, `check` reports the drift naming
# usr/stdint.h, its digest changes, and the incremental `lake build` of the
# already-built library rebuilds and fails, include_c naming usr/stdint.h.
# Then the binding is restored and the library builds again.
work=$(mktemp -d -p /var/tmp lean-ffi-c-lock.XXXXXX)
cp "$binding" "$work/binding.json"
restore() { cp "$work/binding.json" "$root/c/$binding"; rm -rf "$work"; }
trap restore EXIT
usr=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["roots"]["usr"])' "$binding")
python3 -I - "$usr" "$work/usr" csrc/lean.records/*.json <<'PY'
import json, os, shutil, sys
src, dst, recs = sys.argv[1], sys.argv[2], sys.argv[3:]
paths = set()
for r in recs:
    for e in json.load(open(r))["events"]:
        p = e.get("read") or (e.get("lookup") if e.get("found") else None)
        if p and p.startswith("usr/"):
            paths.add(p[len("usr/"):])
for p in sorted(paths):
    os.makedirs(os.path.dirname(os.path.join(dst, p)), exist_ok=True)
    shutil.copyfile(os.path.join(src, p), os.path.join(dst, p))
PY
bind() { printf '{"format":"cfrontend/roots","version":1,"roots":{"usr":"%s"}}\n' "$1" > "$binding"; }
bind "$work/usr"
copy_digest=$("$embed" check --sysroot "$sysroot" csrc/lean.json 2>"$work/check.err")
[ "$copy_digest" = "$digest" ] && [ ! -s "$work/check.err" ] ||
  { echo "header lock self-test: a byte-identical copy of the headers is a drift"; cat "$work/check.err"; exit 1; }
lake build LeanFFIC >"$work/build.log" 2>&1 ||
  { echo "header lock self-test: the library does not build against a copy of the headers"; tail -20 "$work/build.log"; exit 1; }
printf '\n' >> "$work/usr/stdint.h"
bad_digest=$("$embed" check --sysroot "$sysroot" csrc/lean.json 2>"$work/check.err")
grep -q "usr/stdint.h: the file's bytes differ" "$work/check.err" && [ "$bad_digest" != "$digest" ] ||
  { echo "header lock self-test: check did not report a changed usr/stdint.h"; cat "$work/check.err"; exit 1; }
if lake build LeanFFIC >"$work/build.log" 2>&1; then
  echo "header lock self-test: the built library accepted a changed usr/stdint.h"; exit 1
fi
grep -q "include_c: .*usr/stdint.h: the file's bytes differ from the expected record" "$work/build.log" ||
  { echo "header lock self-test: the build failed, but not on usr/stdint.h's drift"; tail -20 "$work/build.log"; exit 1; }
cp "$work/binding.json" "$binding"
lake build LeanFFIC >"$work/build.log" 2>&1 ||
  { echo "header lock self-test: the library does not build after the binding is restored"; tail -20 "$work/build.log"; exit 1; }
echo "header lock self-test: a copy of the headers is no drift; one changed byte of usr/stdint.h is reported by check and fails the incremental build"
lake build CChecks >/dev/null 2>&1 || true
chk_tmp=$(mktemp -d -p /var/tmp lean-ffi-check-c.XXXXXX)
if ! out=$(TMPDIR="$chk_tmp" lake lean checks/CheckAxiomsC.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "the axiom check of c failed"; grep -E "error" <<<"$out"; exit 1
fi
rm -rf "$chk_tmp"
grep -o "check-axioms: .*" <<<"$out" || { echo "the axiom check of c printed no summary"; exit 1; }
cd "$root"
scripts/c-fixtures.sh
