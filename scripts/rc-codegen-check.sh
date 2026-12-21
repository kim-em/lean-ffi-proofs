#!/usr/bin/env bash
# The codegen check behind docs/TRUST.md's m_rc premise: lean.h's plain
# (non-atomic) reads and writes of `m_rc` compile as relaxed atomic loads
# and stores would. fixtures/rc_codegen.c instantiates each RC function of
# lean.h (one C function each) and two ByteArray update loops. It is
# compiled to assembly at -O2 and -O3 twice, against the pinned
# toolchain's lean.h and against the same header with
# docs/upstream/relaxed-rc.md's patch applied (*The patch*, extracted
# from the document and applied with no fuzz), in which every m_rc access
# is a relaxed atomic. scripts/rc_codegen.py then checks, per function:
# - the weak property: every access to bytes 0-3 of an object is one
#   aligned access of the whole 32-bit word (header initialisation of a
#   fresh object may write the whole 64-bit header word), and no
#   unplaceable or unknown access, or code outside the fixture's
#   functions, touches them;
# - the access comparison: the m_rc accesses (role and mnemonic, in
#   order) are the patched header's, up to the known kinds of difference
#   rc_codegen.py lists (the loops by the weak property only);
# - for the toolchain's clang, the pinned compiler: the whole code of
#   every function (operands, branches, labels renumbered) is the patched
#   header's, except for the differences fixtures/rc_codegen.expected
#   records, which must occur exactly. Host compilers get the first two
#   only.
# Compilers:
# - the toolchain's clang (bin/clang, the compiler leanc uses), with its
#   own headers (-nostdinc, include/clang, include), for x86-64 and
#   AArch64 (--target; lean.h in C needs no libc header). Both are
#   required;
# - on an x86-64 host, the host's gcc and clang, if installed, for
#   x86-64, with the system's headers.
# Then the self-test: mutated copies of lean.h must each fail, as meant,
# for the toolchain clang on both targets.
#
# `scripts/rc-codegen-check.sh --record` rewrites fixtures/rc_codegen.expected
# from the toolchain clang's output (after a toolchain bump, whose
# differences must then be reviewed against relaxed-rc.md) and stops.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
leanh="$tc/include/lean/lean.h"
# The lean.h the patch, the fixture's line numbers and docs/TRUST.md cite
# (as scripts/layout-check.sh).
want=2bb87584084a860720c0ee06976fbe1b669ab959e1c27cf8202a7f3e2f12ebd5
[ "$(sha256sum "$leanh" | cut -d' ' -f1)" = "$want" ] ||
  { echo "rc-codegen: $leanh is not the lean.h the check cites (SHA-256 $want)"; exit 1; }
command -v patch >/dev/null || { echo "rc-codegen: needs patch(1)"; exit 1; }
work=$(mktemp -d -p /var/tmp lean-object-model-rc-codegen.XXXXXX); trap 'rm -rf "$work"' EXIT
# header DIR: a copy of the toolchain's include/lean under DIR/lean.
header() { mkdir -p "$1/lean"; cp "$tc"/include/lean/*.h "$1/lean/"; }
header "$work/patched"
python3 -I - docs/upstream/relaxed-rc.md "$work/relaxed-rc.diff" <<'PY'
import sys
s = open(sys.argv[1]).read()
s = s[s.index("\n## The patch\n"):]
a = s.index("```diff\n") + len("```diff\n")
open(sys.argv[2], "w").write(s[a:s.index("\n```", a)] + "\n")
PY
patch --no-backup-if-mismatch -s -F0 "$work/patched/lean/lean.h" < "$work/relaxed-rc.diff" ||
  { echo "rc-codegen: relaxed-rc.md's patch does not apply to $leanh"; exit 1; }
record=0; [ "${1:-}" = --record ] && record=1
expected=fixtures/rc_codegen.expected
flags=(-fPIC -std=gnu17 -DNDEBUG -Wall -Werror)
# configs: "name|compiler|arch|family|strict|extra flags"
configs=("toolchain-clang-x86_64|$tc/bin/clang|x86|clang|1|--target=x86_64-unknown-linux-gnu"
         "toolchain-clang-aarch64|$tc/bin/clang|a64|clang|1|--target=aarch64-unknown-linux-gnu")
if [ "$(uname -m)" = x86_64 ]; then
  for c in gcc clang; do
    p=$(command -v "$c" || true)
    [ -n "$p" ] && configs+=("host-$c|$p|x86|$([ $c = gcc ] && echo gcc || echo clang)|0|")
  done
else
  echo "rc-codegen: not an x86-64 host; the host compilers are not checked"
fi
# compile CC EXTRA HDRDIR OPT OUT: fixtures/rc_codegen.c to assembly.
compile() {
  local extra=() inc=()
  [ -n "$2" ] && extra=("$2")
  case "$(env -i LC_ALL=C "$1" --version 2>/dev/null | head -1)" in
    *clang*) extra+=(-Wno-unknown-warning-option -Wno-gcc-install-dir-libstdcxx);;
  esac
  if [ "$1" = "$tc/bin/clang" ]; then
    inc=(-nostdinc -isystem "$tc/include/clang" -I"$3")
  else
    inc=(-I"$3")
  fi
  env -i LC_ALL=C PATH=/usr/bin:/bin "$1" "-$4" "${flags[@]}" "${extra[@]}" "${inc[@]}" \
    -S fixtures/rc_codegen.c -o "$5" 2>>"$work/cc.log"
}
# run HDRDIR NAME CC ARCH FAMILY STRICT EXTRA OPT [MODE]: compile against
# HDRDIR and the patched header, then compare (MODE: --record).
run() {
  local base="$work/$2.$8" mode=()
  [ -e "$base.patched.s" ] || compile "$3" "$7" "$work/patched" "$8" "$base.patched.s" ||
    { cat "$work/cc.log"; echo "rc-codegen: $2 -$8 failed on the patched header"; return 2; }
  compile "$3" "$7" "$1" "$8" "$base.$(basename "$1").s" ||
    { cat "$work/cc.log"; echo "rc-codegen: $2 -$8 failed on $1"; return 2; }
  if [ "$6" = 1 ]; then mode=("${9:---expect}" "$expected" "$2-$8"); fi
  python3 -I scripts/rc_codegen.py "$4" "$5" "$base.$(basename "$1").s" "$base.patched.s" "${mode[@]}"
}
if [ "$record" = 1 ]; then
  cat > "$expected" <<'TXT'
# Written by `scripts/rc-codegen-check.sh --record`; do not edit by hand.
# The differences, function by function, between fixtures/rc_codegen.c
# compiled by the toolchain's clang against the pinned lean.h and against
# docs/upstream/relaxed-rc.md's relaxed-atomic patch, each function that
# differs recorded whole: " " lines are common, "-" lines the pinned
# header's code, "+" lines the patched one's (whitespace collapsed, local
# labels renumbered). The check requires exactly these. Each difference is a
# kind docs/TRUST.md's m_rc row describes: a load folded into a compare
# (x86-64), the merged reload of lean_dec_ref_known, the hoisted check of
# the two loops, and the merged 64-bit header store of a fresh object.
TXT
  for cfg in "${configs[@]:0:2}"; do
    IFS='|' read -r name cc arch family strict extra <<<"$cfg"
    for opt in O2 O3; do
      run "$tc/include" "$name" "$cc" "$arch" "$family" 1 "$extra" "$opt" --record
    done
  done
  echo "rc-codegen: recorded $expected; review its differences against docs/upstream/relaxed-rc.md"
  exit 0
fi
checked=()
for cfg in "${configs[@]}"; do
  IFS='|' read -r name cc arch family strict extra <<<"$cfg"
  for opt in O2 O3; do
    out=$(run "$tc/include" "$name" "$cc" "$arch" "$family" "$strict" "$extra" "$opt") ||
      { echo "$out"; echo "rc-codegen: the check failed for $name -$opt"; exit 1; }
    echo "rc-codegen: $name -$opt: $out"
  done
  checked+=("$name")
done
echo "rc-codegen: lean.h's m_rc accesses match the relaxed-atomic header's with ${#checked[@]} compiler targets (${checked[*]}), at -O2 and -O3"
# Self-test. Each mutation replaces one exact piece of lean.h's non-TSan
# path; the check must fail with every message given, on both targets of
# the toolchain clang.
mutate() {  # mutate NAME OLD NEW
  local d="$work/mut-$1"
  header "$d"
  python3 -I - "$d/lean/lean.h" "$2" "$3" <<'PY' || { echo "rc-codegen self-test: $1 does not apply"; exit 1; }
import sys
p, old, new = sys.argv[1:]
s = open(p).read()
if s.count(old) != 1:
    sys.exit(1)
open(p, "w").write(s.replace(old, new))
PY
}
selftest() {  # selftest NAME PATTERN...
  local m=$1 cfg name cc arch family strict extra out pat
  shift
  for cfg in "${configs[@]:0:2}"; do
    IFS='|' read -r name cc arch family strict extra <<<"$cfg"
    if out=$(run "$work/mut-$m" "$name" "$cc" "$arch" "$family" "$strict" "$extra" O2); then
      echo "rc-codegen self-test: the mutation $m was accepted by $name"; echo "$out"; exit 1
    fi
    for pat in "$@"; do
      grep -Eq "$pat" <<<"$out" ||
        { echo "rc-codegen self-test: the mutation $m failed for $name, but not as meant ($pat)"; echo "$out"; exit 1; }
    done
  done
}
# A non-atomic read-modify-write that tears: the count added in two
# 16-bit halves (volatile, so that the compiler cannot merge them).
mutate tear-rmw '    o->m_rc = (int)((unsigned)o->m_rc + (unsigned)add);' \
'    volatile unsigned short * h = (volatile unsigned short *)&o->m_rc;
    unsigned v = (h[0] | ((unsigned)h[1] << 16)) + (unsigned)add;
    h[0] = (unsigned short)v; h[1] = (unsigned short)(v >> 16);'
selftest tear-rmw "f_add_rc \(orig\): not one access of the 32-bit m_rc word: .*\(offset 0, 2 bytes\)" \
  "f_add_rc \(orig\): not one access of the 32-bit m_rc word: .*\(offset 2, 2 bytes\)"
# A torn store: lean_internal_set_rc in two halves. Each half is
# reported, the upper one (inside the word) on its own.
mutate tear-store '    o->m_rc = rc;' \
'    ((volatile unsigned short *)&o->m_rc)[0] = (unsigned short)rc;
    ((volatile unsigned short *)&o->m_rc)[1] = (unsigned short)((unsigned)rc >> 16);'
selftest tear-store "f_set_rc \(orig\): not one access of the 32-bit m_rc word: .*\(offset 0, 2 bytes\)" \
  "f_set_rc \(orig\): not one access of the 32-bit m_rc word: .*\(offset 2, 2 bytes\)"
# A wider load: lean_internal_get_rc reads the whole header word.
mutate wide-load '    return o->m_rc;' '    return (int)*(volatile unsigned long long *)o;'
selftest wide-load "f_get_rc \(orig\): not one access of the 32-bit m_rc word: .*\(offset 0, 8 bytes\)"
# A byte of the count read at a run-time offset (an indexed operand).
mutate indexed '    o->m_rc = rc;' \
'    (void)((volatile unsigned char *)&o->m_rc)[rc & 3];
    o->m_rc = rc;'
selftest indexed "f_set_rc \(orig\): an indexed access that may meet bytes 0-3"
# A byte of the count read in an out-of-line helper.
mutate helper 'static inline void lean_internal_set_rc(lean_object* o, int rc) {' \
'static __attribute__((noinline)) void lean_mut_peek(lean_object * o) {
    (void)((volatile unsigned char *)&o->m_rc)[1];
}
static inline void lean_internal_set_rc(lean_object* o, int rc) {
    lean_mut_peek(o);'
selftest helper "lean_mut_peek \(orig\): m_rc accesses outside the fixture's functions" \
  "^rc-codegen: lean_mut_peek: the code differs"
# A duplicated load, each one a well-formed 32-bit access: lean_dec_ref
# re-reads the count through a volatile lvalue, so its two reads cannot
# merge. The access comparison catches it.
mutate reload '    } else if (lean_internal_get_rc(o) != 0) {
        lean_dec_ref_cold(o);' '    } else if (*(volatile int *)&o->m_rc != 0) {
        lean_dec_ref_cold(o);'
selftest reload "^rc-codegen: f_dec: the m_rc accesses differ"
# An inverted branch, with the same accesses: lean_inc_ref_n's atomic
# decrement taken for exactly the counts it must skip. Only the code
# comparison catches it.
mutate branch '    } else if (lean_is_unstuck_mt(o)) {' '    } else if (!lean_is_unstuck_mt(o)) {'
selftest branch "^rc-codegen: f_inc: the code differs"
for cfg in "${configs[@]:0:2}"; do
  IFS='|' read -r name cc arch family strict extra <<<"$cfg"
  out=$(run "$work/mut-branch" "$name" "$cc" "$arch" "$family" 0 "$extra" O2) ||
    { echo "rc-codegen self-test: the mutation branch already fails the access checks for $name"; echo "$out"; exit 1; }
done
# Code emitted by a directive (here a no-op) inside a function.
mutate directive '    o->m_rc = rc;' '    __asm__ __volatile__(".byte 0x90");
    o->m_rc = rc;'
selftest directive "f_set_rc \(orig\): unrecognised access to bytes 0-3 of an object: \.byte"
# Alignment padding with a fill that is code (int3 on x86-64), and code
# in a custom executable section.
mutate fill '    o->m_rc = rc;' '    __asm__ __volatile__(".p2align 3, 0xcc");
    o->m_rc = rc;'
selftest fill "f_set_rc \(orig\): unrecognised access to bytes 0-3 of an object: \.p2align"
# On AArch64 an x86 no-op fill is code too (0x90909090 words).
mutate fill90 '    o->m_rc = rc;' '    __asm__ __volatile__(".p2align 5, 0x90");
    o->m_rc = rc;'
out=$(run "$work/mut-fill90" toolchain-clang-aarch64 "$tc/bin/clang" a64 clang 1 --target=aarch64-unknown-linux-gnu O2) &&
  { echo "rc-codegen self-test: the mutation fill90 was accepted on AArch64"; exit 1; }
grep -q "unrecognised access to bytes 0-3 of an object: \.p2align" <<<"$out" ||
  { echo "rc-codegen self-test: the mutation fill90 failed on AArch64, but not as meant"; echo "$out"; exit 1; }
mutate xsection '    o->m_rc = rc;' '    __asm__ __volatile__(".pushsection .lom_x,\"ax\"\n.byte 0x90\n.popsection");
    o->m_rc = rc;'
selftest xsection "unrecognised access to bytes 0-3 of an object: \.byte"
mutate xsection-quoted '    o->m_rc = rc;' '    __asm__ __volatile__(".section \"lom code\",\"ax\",@progbits\n.byte 0x90\n.text");
    o->m_rc = rc;'
selftest xsection-quoted "unrecognised access to bytes 0-3 of an object: \.byte"
echo "rc-codegen self-test: a torn read-modify-write, a torn store, a wide load, an indexed byte read, an out-of-line byte read, a duplicated load, an inverted branch (which passes the access checks), a directive emitting code, a code fill (and an x86 fill on AArch64) and code in custom executable sections are each rejected"
