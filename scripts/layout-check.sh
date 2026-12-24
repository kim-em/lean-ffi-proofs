#!/usr/bin/env bash
# The layout check (PLAN.md, *Testing*): `LeanObjectModel.Layout`'s
# constants against the pinned toolchain's lean.h. `layoutheader` prints
# them as lom_layout.h; fixtures/layout.c checks each against lean.h's
# structs and macros (offsetof, sizeof and _Static_assert, and the
# header's bit-fields at run time), and must name every macro the header
# defines. It is compiled and run with each compiler present:
# - the toolchain's clang (bin/clang) with the extern profile's flags
#   (verified_extern's `pinnedFlags`, -O2 -fPIC -std=gnu17, and -DNDEBUG,
#   PLAN.md) and the header search leanc gives it (-nostdinc, the
#   toolchain's own freestanding headers include/clang and include, and
#   no libc header), in an environment of LC_ALL=C only, then linked by
#   leanc. This is the toolchain clang's layout of lean.h, not the
#   `clang` level's whole pipeline (lean-c-frontend's headers, the scan);
# - the host's clang and gcc, if installed, with the same flags and the
#   system's headers.
# Then the self-test: with one constant perturbed in the header, a
# compile-time one and a run-time one (a bit-field), the check must fail.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
leanh="$tc/include/lean/lean.h"
# The lean.h that layout.c's line numbers refer to.
want=2bb87584084a860720c0ee06976fbe1b669ab959e1c27cf8202a7f3e2f12ebd5
[ "$(sha256sum "$leanh" | cut -d' ' -f1)" = "$want" ] ||
  { echo "layout: $leanh is not the lean.h layout.c cites (SHA-256 $want)"; exit 1; }
work=$(mktemp -d -p /var/tmp lean-object-model-layout.XXXXXX); trap 'rm -rf "$work"' EXIT
lake build layoutheader >/dev/null
.lake/build/bin/layoutheader > "$work/lom_layout.h"
names=$(sed -n 's/^#define \(LOM_[A-Za-z0-9_]*\) .*/\1/p' "$work/lom_layout.h")
[ "$(wc -l <<<"$names")" -ge 50 ] || { echo "layout: only $(wc -l <<<"$names") constants generated"; exit 1; }
flags=(-O2 -fPIC -std=gnu17 -DNDEBUG -Wall -Werror)
compilers=("$tc/bin/clang")
for c in clang gcc; do
  p=$(command -v "$c" || true); [ -n "$p" ] && compilers+=("$p")
done
# check DIR CC [SRC]: compile and run SRC (fixtures/layout.c) against DIR/lom_layout.h.
# (A clang driver warns, here an error, that it would rather choose another
# GCC installation's libstdc++; this C has no use for either.)
check() {
  local extra=() inc=() src=${3:-fixtures/layout.c}
  case "$(env -i LC_ALL=C "$2" --version 2>/dev/null | head -1)" in
    *clang*) extra=(-Wno-unknown-warning-option -Wno-gcc-install-dir-libstdcxx);;
  esac
  if [ "$2" = "$tc/bin/clang" ]; then
    inc=(-nostdinc -isystem "$tc/include/clang" -I"$tc/include" -I"$1")
    env -i LC_ALL=C "$2" "${flags[@]}" "${extra[@]}" "${inc[@]}" -E "$src" -o "$1/layout.i" 2>"$1/cc.log" &&
    env -i LC_ALL=C "$2" "${flags[@]}" "${extra[@]}" "${inc[@]}" -c "$src" -o "$1/layout.o" 2>>"$1/cc.log" &&
      "$tc/bin/leanc" "$1/layout.o" -o "$1/layout" 2>>"$1/cc.log"
  else
    inc=(-I"$tc/include" -I"$1")
    env -i LC_ALL=C PATH=/usr/bin:/bin "$2" "${flags[@]}" "${extra[@]}" "${inc[@]}" -E "$src" \
      -o "$1/layout.i" 2>"$1/cc.log" &&
    env -i LC_ALL=C PATH=/usr/bin:/bin "$2" "${flags[@]}" "${extra[@]}" "${inc[@]}" "$src" \
      -o "$1/layout" 2>>"$1/cc.log"
  fi && "$1/layout"
}
# coverage DIR: from layout.c as the compiler preprocessed it (DIR/layout.i),
# every generated macro must be named in a surviving CHECK or FIELD marker
# ("<<" "A" "|" "B" ">>") or else in a NOT_LEAN_H marker, and not both.
coverage() {
  python3 -I - "$1/layout.i" "$work/lom_layout.h" <<'PY'
import re, sys
pre, hdr = (open(f).read() for f in sys.argv[1:])
names = re.findall(r"^#define (LOM_\w+) ", hdr, re.M)
checked, skipped = set(), set()
for a, b in re.findall(r'"<<" "((?:[^"\\]|\\.)*)" "\|" "((?:[^"\\]|\\.)*)" ">>"', pre):
    checked |= set(re.findall(r"\bLOM_\w+", a + " " + b))
skipped = set(re.findall(r'"<<NOT_LEAN_H" "(LOM_\w+)" ">>"', pre))
bad = [n for n in names if (n in checked) == (n in skipped)]
if bad or len(names) < 50:
    print(f"layout: neither checked nor listed as not lean.h's (or both): {bad}; {len(names)} generated")
    sys.exit(1)
print(f"{len([n for n in names if n in checked])} {' '.join(n for n in names if n in skipped)}")
PY
}
for cc in "${compilers[@]}"; do
  echo "layout: $cc ($(env -i LC_ALL=C PATH=/usr/bin:/bin "$cc" --version 2>/dev/null | head -1))"
  check "$work" "$cc" || { cat "$work/cc.log"; echo "layout: the check failed with $cc"; exit 1; }
  cov=$(coverage "$work") || { echo "$cov"; exit 1; }
done
echo "layout: ${cov%% *} constants checked with each of ${#compilers[@]} compilers; not lean.h's: ${cov#* }"
# Self-test: one constant off by one, each rejected at the stage meant:
# a static assertion naming it (ctorObjsOff, rcSticky), or a binary that
# builds and runs and reports the bit-field (offTag, m_tag's byte).
selftest() {  # selftest MACRO STAGE PATTERN
  local d="$work/mut-$1"
  mkdir "$d"
  sed "s/^#define $1 \(.*\)$/#define $1 (\1 + 1)/" "$work/lom_layout.h" > "$d/lom_layout.h"
  cmp -s "$work/lom_layout.h" "$d/lom_layout.h" && { echo "layout self-test: $1 not perturbed"; exit 1; }
  for cc in "${compilers[@]}"; do
    rm -f "$d/layout" "$d/layout.o"
    if check "$d" "$cc" > "$d/run.log" 2>&1; then
      echo "layout self-test: $1 perturbed was not reported by $cc"; exit 1
    fi
    if [ "$2" = compile ]; then
      [ ! -e "$d/layout" ] && grep -q "static assert.*$3" "$d/cc.log" ||
        { echo "layout self-test: $1 perturbed: no static assertion $3 from $cc"; exit 1; }
    else
      [ -x "$d/layout" ] && grep -q "$3" "$d/run.log" ||
        { echo "layout self-test: $1 perturbed: no run-time report of $3 from $cc"; exit 1; }
    fi
  done
}
selftest LOM_ctorObjsOff compile "lean.h:229 ctor m_objs"
selftest LOM_rcSticky compile "lean.h:679 LEAN_RC_STICKY"
selftest LOM_offTag run "lean.h:192 m_tag"
# The pointer width (the target-platform row): layout.c with its assertion's
# 8 changed to 4, exactly once, must fail to compile with that assertion.
d="$work/mut-ptr"
mkdir "$d"
cp "$work/lom_layout.h" "$d/"
n=$(grep -c '^_Static_assert(sizeof(void\*) == 8, "lean-object-model requires 8-byte pointers' fixtures/layout.c)
[ "$n" = 1 ] || { echo "layout self-test: $n pointer-width assertions in fixtures/layout.c, not 1"; exit 1; }
sed 's/^_Static_assert(sizeof(void\*) == 8, "lean-object-model/_Static_assert(sizeof(void*) == 4, "lean-object-model/' \
  fixtures/layout.c > "$d/layout.c"
for cc in "${compilers[@]}"; do
  rm -f "$d/layout" "$d/layout.o"
  if check "$d" "$cc" "$d/layout.c" > "$d/run.log" 2>&1; then
    echo "layout self-test: a 4-byte pointer assertion was not rejected by $cc"; exit 1
  fi
  [ ! -e "$d/layout" ] && grep -q "static assert.*requires 8-byte pointers" "$d/cc.log" ||
    { echo "layout self-test: a 4-byte pointer assertion: no static assertion from $cc"; exit 1; }
done
echo "layout self-test: a perturbed constant is reported, at compile and at run time; a 4-byte pointer target is rejected"
