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
# Each macro in a CHECK(...) of layout.c or its table of bit-fields
# checked at run time, or else in its NOT_LEAN_H list, and not both.
checked=0; unchecked=()
for n in $names; do
  c=$(grep -cE "^CHECK\(.*\b$n\b|^ *\{\"lean\.h:[0-9]+ [^\"]*\", $n," fixtures/layout.c || true)
  u=$(grep -cxF "NOT_LEAN_H($n)" fixtures/layout.c || true)
  if [ "$c" -gt 0 ] && [ "$u" = 0 ]; then checked=$((checked + 1))
  elif [ "$c" = 0 ] && [ "$u" = 1 ]; then unchecked+=("$n")
  else echo "layout: fixtures/layout.c neither checks $n nor lists it as not lean.h's (or both)"; exit 1
  fi
done
flags=(-O2 -fPIC -std=gnu17 -DNDEBUG -Wall -Werror)
compilers=("$tc/bin/clang")
for c in clang gcc; do
  p=$(command -v "$c" || true); [ -n "$p" ] && compilers+=("$p")
done
# check DIR CC: compile and run layout.c against DIR/lom_layout.h.
# (A clang driver warns, here an error, that it would rather choose another
# GCC installation's libstdc++; this C has no use for either.)
check() {
  local extra=()
  case "$(env -i LC_ALL=C "$2" --version 2>/dev/null | head -1)" in
    *clang*) extra=(-Wno-unknown-warning-option -Wno-gcc-install-dir-libstdcxx);;
  esac
  if [ "$2" = "$tc/bin/clang" ]; then
    env -i LC_ALL=C "$2" "${flags[@]}" "${extra[@]}" -nostdinc -isystem "$tc/include/clang" \
      -I"$tc/include" -I"$1" -c fixtures/layout.c -o "$1/layout.o" 2>"$1/cc.log" &&
      "$tc/bin/leanc" "$1/layout.o" -o "$1/layout" 2>>"$1/cc.log"
  else
    env -i LC_ALL=C PATH=/usr/bin:/bin "$2" "${flags[@]}" "${extra[@]}" -I"$tc/include" -I"$1" \
      fixtures/layout.c -o "$1/layout" 2>"$1/cc.log"
  fi && "$1/layout"
}
for cc in "${compilers[@]}"; do
  echo "layout: $cc ($(env -i LC_ALL=C PATH=/usr/bin:/bin "$cc" --version 2>/dev/null | head -1))"
  check "$work" "$cc" || { cat "$work/cc.log"; echo "layout: the check failed with $cc"; exit 1; }
done
echo "layout: $checked constants checked with ${#compilers[@]} compilers; not lean.h's: ${unchecked[*]}"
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
echo "layout self-test: a perturbed constant is reported, at compile and at run time"
