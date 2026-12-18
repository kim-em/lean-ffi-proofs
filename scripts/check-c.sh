#!/usr/bin/env bash
# The `c` package's part of scripts/check.sh (PLAN.md, *CI*):
# - the header lock (PLAN.md, *The packages*, `c`, *Header lock*): the
#   local binding of the manifest's machine root, the replay of every
#   expected record (`lean-cfront-embed check`), and its self-test, in an
#   isolated copy of the workspace (one changed byte of a C library
#   header, the records unchanged, is reported by `check` and fails the
#   incremental build of the built library);
# - the library and its tests, whose build checks the frozen ASTs;
# - the axiom check of `LeanFFIC` and `LeanFFICTests`;
# - the fixtures' C, run against the Lean definitions (scripts/c-fixtures.sh).
#
# The manifest's root `usr` is the host's C library headers, bound by
# c/csrc/lean.local.json, which is not checked in: written here, to
# $LEANFFI_C_USR_INCLUDE (default /usr/include), unless `usr` is bound. The
# records hash those headers, so another host's headers are a drift,
# reported naming the file. The frontend also reads a roots file
# `cfrontend-roots.local.json` (in c/csrc/ or c/ here, or in the root of a
# workspace that has `leanffi_c` in .lake/packages) and the one
# $CFRONTEND_ROOTS names (lean-c-frontend #252, docs/INTERFACE.md, *Pinned
# environments*). The variable is unset here, since Lake's sandbox does
# not pass it on to `include_c` either, and the self-test's copy leaves
# every roots file out, as it leaves the local binding out. A roots file
# in c/csrc/ or c/ that binds `usr` elsewhere is an ambiguous binding, an
# error of the replay and the build.
set -euo pipefail
unset CFRONTEND_ROOTS
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/c"
# The artifact cache (on unless the caller turned it off), so the lock
# self-test's baseline below restores this run's artifacts.
export LAKE_ARTIFACT_CACHE=${LAKE_ARTIFACT_CACHE:-true}
binding=csrc/lean.local.json
# The directory `usr` is bound to: by the local binding (a relative
# directory relative to c/, the current directory), else by a roots file
# in c/csrc/ or c/ (relative to the file's directory). The local binding
# is written only when none of them binds `usr`, so it never makes an
# existing binding ambiguous. (Files that disagree are the frontend's
# error, reported by the replay below.)
usr_bound() {
  python3 -I - "$binding" csrc/cfrontend-roots.local.json cfrontend-roots.local.json <<'PY'
import json, os, sys
for i, f in enumerate(sys.argv[1:]):
    if not os.path.isfile(f):
        continue
    d = json.load(open(f)).get("roots", {}).get("usr")
    if d is not None:
        print(os.path.abspath(d if i == 0 else os.path.join(os.path.dirname(f), d)))
        sys.exit(0)
sys.exit(1)
PY
}
if ! usr=$(usr_bound); then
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
# Self-test of the lock, with the records unchanged, in an isolated
# workspace: a copy, under /var/tmp, of `core/` and `c/` (with the checked-
# out dependencies, without any build output), whose own local binding
# points the root `usr` at a scratch tree holding a copy of every C
# library header the records find. The live checkout and its binding are
# never touched.
# - Baseline, with the byte-identical copy: `check` prints the same digest,
#   and the library builds. This build has the inputs of the normal one,
#   so it is a hit in Lake's artifact cache (on by default here and in CI,
#   which keeps the cache with the build directories);
#   LAKE_RESTORE_ARTIFACTS puts the artifacts in the copy's build
#   directories.
# - Mutation, with one byte of `stdint.h` changed, LAKE_ARTIFACT_CACHE=false
#   (so nothing of it reaches the shared cache): `check` reports the drift
#   naming usr/stdint.h, its digest changes, and the incremental build of
#   the already-built library rebuilds and fails, include_c naming
#   usr/stdint.h.
work=$(mktemp -d -p /var/tmp lean-ffi-c-lock.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/ws"
(cd "$root" && tar -c --exclude=.lake --exclude="c/$binding" --exclude=cfrontend-roots.local.json core c | tar -x -C "$work/ws")
mkdir -p "$work/ws/c/.lake/packages"
for d in .lake/packages/*/; do
  (cd "$d" && tar -c --exclude=./.lake .) | (mkdir -p "$work/ws/c/$d" && tar -x -C "$work/ws/c/$d")
done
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
# The live binding is excluded from the copy above, so this is a new
# regular file, never a symlink to the live or a shared binding.
[ ! -e "$work/ws/c/$binding" ] && [ ! -L "$work/ws/c/$binding" ]
printf '{"format":"cfrontend/roots","version":1,"roots":{"usr":"%s"}}\n' "$work/usr" > "$work/ws/c/$binding"
(
  cd "$work/ws/c"
  LAKE_RESTORE_ARTIFACTS=true lake build LeanFFIC lean-cfront-embed >"$work/build.log" 2>&1 ||
    { echo "header lock self-test: the library does not build against a copy of the headers"; tail -20 "$work/build.log"; exit 1; }
  copy_digest=$("$embed" check --sysroot "$sysroot" csrc/lean.json 2>"$work/check.err")
  [ "$copy_digest" = "$digest" ] && [ ! -s "$work/check.err" ] ||
    { echo "header lock self-test: a byte-identical copy of the headers is a drift"; cat "$work/check.err"; exit 1; }
  printf '\n' >> "$work/usr/stdint.h"
  bad_digest=$("$embed" check --sysroot "$sysroot" csrc/lean.json 2>"$work/check.err")
  grep -q "usr/stdint.h: the file's bytes differ" "$work/check.err" && [ "$bad_digest" != "$digest" ] ||
    { echo "header lock self-test: check did not report a changed usr/stdint.h"; cat "$work/check.err"; exit 1; }
  if LAKE_ARTIFACT_CACHE=false lake build LeanFFIC >"$work/build.log" 2>&1; then
    echo "header lock self-test: the built library accepted a changed usr/stdint.h"; exit 1
  fi
  grep -q "include_c: .*usr/stdint.h: the file's bytes differ from the expected record" "$work/build.log" ||
    { echo "header lock self-test: the build failed, but not on usr/stdint.h's drift"; tail -20 "$work/build.log"; exit 1; }
)
rm -rf "$work"; trap - EXIT
echo "header lock self-test: a copy of the headers is no drift; one changed byte of usr/stdint.h is reported by check and fails the incremental build"
# `lake lean` builds the imports itself and elaborates the check here,
# so a cached build cannot skip it.
chk_tmp=$(mktemp -d -p /var/tmp lean-ffi-check-c.XXXXXX)
if ! out=$(TMPDIR="$chk_tmp" lake lean checks/CheckAxiomsC.lean 2>&1); then
  rm -rf "$chk_tmp"; echo "the axiom check of c failed"; grep -E "error" <<<"$out"; exit 1
fi
rm -rf "$chk_tmp"
grep -o "check-axioms: .*" <<<"$out" || { echo "the axiom check of c printed no summary"; exit 1; }
cd "$root"
scripts/c-fixtures.sh
