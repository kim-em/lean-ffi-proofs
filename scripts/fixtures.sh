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
# derived there).
block() { sed -n '/^-- BEGIN derived types$/,/^-- END derived types$/p' "$1"; }
cmp -s <(block fixtures/Values.lean) <(block tests/LeanFFICoreTests/DeriveTypes.lean) &&
  [ -n "$(block fixtures/Values.lean)" ] ||
  { echo "fixtures: the derived types in Values.lean and DeriveTypes.lean differ"; exit 1; }
# The scalar-area sizes of the derived types' constructors, per builder:
# each allocation of such a constructor in the C emitted for the builder
# (the export and every function and static object it reaches) must have
# that size, and the table becomes derived_sizes.h, which dump.c's
# `note_scalars` calls read.
cat > "$work/sizes.py" <<'PY'
import re, sys
work = sys.argv[1]
# name: (tag, object fields, usize fields, ssize), from the compiler's layouts
ctors = {"REC": (0, 2, 1, 24), "SHAPE_CIRCLE": (1, 1, 0, 4), "SHAPE_RECT": (2, 0, 1, 5),
         "SHAPE_BIG": (3, 0, 0, 12), "TREE_LEAF": (0, 0, 0, 1), "TREE_NODE": (1, 2, 0, 4)}
paths = {"lean_fx_rec": ["REC"], "lean_fx_shapes": ["SHAPE_CIRCLE", "SHAPE_RECT", "SHAPE_BIG"],
         "lean_fx_shape_lit": ["SHAPE_CIRCLE", "SHAPE_RECT", "SHAPE_BIG"],
         "lean_fx_tree": ["TREE_LEAF", "TREE_NODE"]}
def sse(u, s):  # EmitC's ctorScalarSizeExpression
    return f"{s}" if u == 0 else f"sizeof(size_t)*{u}" if s == 0 else f"sizeof(size_t)*{u} + {s}"
src = open(f"{work}/Values.c").read().split("\n")
funcs, statics, i = {}, {}, 0
while i < len(src):
    l = src[i]
    m = re.match(r"(?:LEAN_EXPORT |static )?[\w\* ]*?\b(\w+)\([^;]*\)\{$", l)
    if m:
        depth, j = l.count("{") - l.count("}"), i + 1
        while depth > 0:
            depth += src[j].count("{") - src[j].count("}"); j += 1
        funcs[m.group(1)] = "\n".join(src[i:j]); i = j; continue
    m = re.match(r"static const lean_ctor_object (\w+) = (.*);$", l)
    if m: statics[m.group(1)] = m.group(2)
    i += 1
def closure(root):
    seen, todo, text = set(), [root], []
    while todo:
        n = todo.pop()
        for k in (n, n + "_value"):
            if k in seen or (k not in funcs and k not in statics): continue
            seen.add(k); t = funcs.get(k, statics.get(k)); text.append((k in statics, t))
            todo += re.findall(r"[A-Za-z_]\w*", t)
    return text
bad = 0
for root, names in paths.items():
    if root not in funcs: print(f"fixtures: no {root} in Values.c"); bad = 1; continue
    allocs, heads = [], []
    for is_static, t in closure(root):
        if is_static:
            heads += re.findall(r"\.m_cs_sz = sizeof\(lean_ctor_object\) \+ sizeof\(void\*\)\*(\d+) \+ (.*?), \.m_other = (\d+), \.m_tag = (\d+)\}", t)
        else:
            allocs += re.findall(r"lean_alloc_ctor\((\d+), (\d+), ([^;]*)\);", t)
    for n in names:
        tag, objs, u, ss = ctors[n]
        a = [e for (t, o, e) in allocs if (int(t), int(o)) == (tag, objs)]
        h = [e for (o, e, o2, t) in heads if (int(t), int(o2)) == (tag, objs)]
        if not a and not h:
            print(f"fixtures: {root} allocates no {n}"); bad = 1
        for e in a:
            if e != sse(u, ss): print(f"fixtures: {root} allocates {n} with {e}, not {sse(u, ss)}"); bad = 1
        for e in h:  # static objects round the scalar area up to a word
            if e != sse(u, (ss + 7) // 8 * 8): print(f"fixtures: {root} has a static {n} of {e}"); bad = 1
with open(f"{work}/derived_sizes.h", "w") as f:
    for n, (_, _, u, ss) in ctors.items(): f.write(f"#define SSZ_{n} {8 * u + ss}\n")
# Builders of unboxed derived types return the C type their derived
# `repr` says: an enumeration (`Color`, three constructors: `.u8`) and a
# single-field structure of a `UInt64` (`Meters`: `.u64`).
rettypes = {"lean_fx_color": "uint8_t", "lean_fx_meters_raw": "uint64_t"}
for f, ty in rettypes.items():
    rets = [l.split()[1] for l in src if re.match(rf"LEAN_EXPORT \S+ {f}\(", l)]
    if not rets or any(r != ty for r in rets):
        print(f"fixtures: {f} returns {rets} in Values.c, not {ty}"); bad = 1
sys.exit(bad)
PY
python3 -I "$work/sizes.py" "$work"
# Its self-test: one builder allocating a wider scalar area (same extent).
mkdir "$work/mut-sizes"
python3 -I - "$work" <<'PY'
import re, sys
w = sys.argv[1]; src = open(f"{w}/Values.c").read()
i = src.index("LEAN_EXPORT lean_object* lean_fx_shapes(lean_object* v")
j = src.index("lean_alloc_ctor(3, 0, 12);", i)
open(f"{w}/mut-sizes/Values.c", "w").write(src[:j] + "lean_alloc_ctor(3, 0, 16);" + src[j + 26:])
PY
if python3 -I "$work/sizes.py" "$work/mut-sizes" >/dev/null; then
  echo "fixtures self-test: a wrong scalar size in lean_fx_shapes was not reported"; exit 1
fi
# And with the enumeration's builder returning a wider type.
mkdir "$work/mut-enum"
sed 's/^LEAN_EXPORT uint8_t lean_fx_color(/LEAN_EXPORT uint16_t lean_fx_color(/' "$work/Values.c" > "$work/mut-enum/Values.c"
cmp -s "$work/Values.c" "$work/mut-enum/Values.c" && { echo "fixtures self-test: the enum mutation changed nothing"; exit 1; }
if python3 -I "$work/sizes.py" "$work/mut-enum" >/dev/null; then
  echo "fixtures self-test: a wrong return type of lean_fx_color was not reported"; exit 1
fi
# The dumper calls them with the same types.
for d in 'uint8_t lean_fx_color(lean_object *);' 'uint64_t lean_fx_meters_raw(lean_object *);'; do
  grep -qxF "$d" fixtures/dump.c || { echo "fixtures: dump.c does not declare $d"; exit 1; }
done
# And a single-field structure's builder returning an object, not its scalar.
mkdir "$work/mut-wrap"
sed 's/^LEAN_EXPORT uint64_t lean_fx_meters_raw(/LEAN_EXPORT lean_object* lean_fx_meters_raw(/' "$work/Values.c" > "$work/mut-wrap/Values.c"
cmp -s "$work/Values.c" "$work/mut-wrap/Values.c" && { echo "fixtures self-test: the wrapper mutation changed nothing"; exit 1; }
if python3 -I "$work/sizes.py" "$work/mut-wrap" >/dev/null; then
  echo "fixtures self-test: a wrong return type of lean_fx_meters_raw was not reported"; exit 1
fi
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -I"$work" -c fixtures/dump.c -o "$work/dump.o"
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
# A tag-only change of a derived constructor (fields, counts and bytes
# unchanged): only `CtorObjAt`'s tag can reject it.
def rec_tag(b):
    assert b[12:16] == "0200", b  # m_other = 2, m_tag = 0
    return b[:14] + "01" + b[16:]
mutate("rec-tag", "derived_rec", rec_tag)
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
# A big number's limbs (in GMP's block, outside its extent): a flipped
# limb byte, and an extra zero limb (an unnormalized value).
def limbs(name, fixture, f):
    out, cur, done = [], None, False
    for l in lines:
        if l.startswith("fixture"): cur = l.split()[1]
        if not done and l.startswith("limbs") and cur == fixture:
            p = l.split(); p[2] = f(p[2]); l = " ".join(p); done = True
        out.append(l)
    assert done, fixture
    open(f"{work}/mut-{name}.txt", "w").write("\n".join(out))
limbs("limb", "nat_big_cstr", lambda b: b[:-2] + "%02x" % (int(b[-2:], 16) ^ 1))
limbs("toplimb", "nat_big_u64", lambda b: b + "00" * 8)
PY
for m in payload size cssz pointer tag rec-tag nul scalar limb toplimb; do
  if "$check" "$work/mut-$m.txt" >/dev/null 2>&1; then
    echo "fixtures self-test: the $m corruption was not reported"; exit 1
  fi
done
# The contract fixtures: runtime calls against the contracts.
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts.o"
"$tc/bin/leanc" "$work/contracts.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts"
# The copies need LEAN_ABORT_ON_NONLINEAR unset (PLAN.md, *The trust story*).
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts" > "$work/contracts.txt"
lake build contractcheck >/dev/null
.lake/build/bin/contractcheck "$work/contracts.txt"
# A wrong count must be reported.
sed '0,/^inc 2 1 3$/s//inc 2 1 4/' "$work/contracts.txt" > "$work/contracts-mut.txt"
cmp -s "$work/contracts.txt" "$work/contracts-mut.txt" && { echo "contracts self-test: mutation not applied"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-mut.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a wrong count was not reported"; exit 1
fi
# Milestone 4: a wrong deletion, free size, copy or element count must be
# reported. Each mutation edits the first record matching its prefix.
python3 -I - "$work" <<'PY'
import sys
work = sys.argv[1]
lines = open(f"{work}/contracts.txt").read().split("\n")
def mutate(name, prefix, f):
    out, done = [], False
    for l in lines:
        if not done and l.startswith(prefix):
            m = f(l); assert m != l, name; l = m; done = True
        out.append(l)
    assert done, name
    open(f"{work}/cmut-{name}.txt", "w").write("\n".join(out))
def field(i, g):
    return lambda l: " ".join(g(p) if j == i else p for j, p in enumerate(l.split(" ")))
# a survivor's count, the free order (the shared node before its second
# drop), a free size, a node left unfreed, the copy's bytes, an element's
# count, and lean_free_object's size
mutate("survivor", "del dec c.1.0.n1.n2.s5", field(4, lambda p: p.replace("1.1", "1.2")))
mutate("order", "del dec c.1.0.n1.n2,c.1.0.n3", field(3, lambda p: "0.-,2.-,3.-,1.-,4.1b"))
mutate("size", "del dec c.1.0.n1.n2.s5", field(3, lambda p: p.replace("2.20", "2.28")))
mutate("unfreed", "del dec a.1.3", field(3, lambda p: p.rsplit(",", 1)[0]))
mutate("copybytes", "copy s c 2 1 ", field(9, lambda p: p[:-2] + "00"))
mutate("elemcount", "carray c 2 ", field(12, lambda p: p.replace("1.2.4", "1.2.3")))
mutate("fobj", "fobj s 7", field(3, lambda p: "0.20"))
# the diamond's siblings popped in field order rather than the
# worklist's LIFO order, a shared array's element counts left out, an
# ensure_exclusive copy at another capacity than the source's (record and
# header both changed), and a reused argument whose payload changed
mutate("sibling", "del dec c.1.0.n1.n2,c.1.0.n3", field(3, lambda p: "0.-,1.-,2.-,3.-,4.1b"))
mutate("noercs", "carray c 2 ", field(12, lambda p: "-"))
def cap7(l):
    p = l.split(" "); p[7] = "7"; p[9] = p[9][:32] + "07" + p[9][34:]; return " ".join(p)
mutate("ensurecap", "copy s e 2 ", cap7)
mutate("reuse", "copy s e 1 ", field(9, lambda p: p[:-2] + "00"))
# a byte flipped in a surviving argument's payload, or in a surviving
# array argument's element, after the copy; and the element counts of a
# multi-threaded final array copy without its deletion's drops
def flip(p):
    return p[:-2] + ("%02x" % (int(p[-2:], 16) ^ 1))
mutate("srcbyte", "copy s c 2 ", field(13, flip))
mutate("srcelem", "carray c 2 0 4 0 ", field(14, lambda p: p[:-16] + flip(p[-16:-14]) + p[-14:]))
mutate("mtelems", "carray c -1 0 4 0 n1", field(12, lambda p: "1.2.4,2.3.4"))
# a surviving array argument's snapshots both cut to their headers, and a
# final multi-threaded array copy that moves its element references (no
# increments, no drops) from an element just above the sticky-drop
# threshold
def heads(l):
    p = l.split(" "); p[13] = p[13][:48]; p[14] = p[14][:48]; return " ".join(p)
mutate("truncate", "carray c 2 0 4 0 ", heads)
mutate("move", "carray c -1 0 6 0 ",
       field(12, lambda p: ",".join(e.rsplit(".", 1)[0] + "." + e.split(".")[1] for e in p.split(","))))
# Big numbers: a result limb flipped, a comparison's answer flipped, a
# big result's count, and a big result's sign
def limbflip(p):
    a, bs, ls, ops = p.split(":"); return a + ":" + bs + ":" + flip(ls) + ":" + ops
mutate("numlimb", "num n badd 1267650600228229401496703205381 ", field(5, limbflip))
mutate("numbool", "num n beq 9223372036854775808 9223372036854775808 ", field(5, lambda p: "b0"))
def numrc(p):
    a, bs, ls, ops = p.split(":"); return a + ":02" + bs[2:] + ":" + ls + ":" + ops
mutate("numrc", "num n bmul 5 18446744073709551616 ", field(5, numrc))
def numsign(p):
    a, bs, ls, ops = p.split(":"); return a + ":" + bs[:24] + "ffffffff" + bs[32:] + ":" + ls + ":" + ops
mutate("numsign", "num n u64 18446744073709551615 ", field(5, numsign))
# Closures: a shared closure freed, the code's arguments reordered, an
# under-application's closure with another argument, an exclusive
# closure's fixed argument incremented, an under-application's result of
# another code than the input's, a shared closure not dropped, a
# lean_apply_m over-application calling before the release, and a
# scalar callee's argument not dropped
mutate("applyfree", "apply k rec2 2 1 2 1 ", field(8, lambda p: "0.20"))
mutate("applyargs", "apply k rec3 3 2 1 1 ", field(7, lambda p: p.replace(".n1.n2", ".n2.n1")))
mutate("applyfix", "apply k rec3 3 1 1 1 ", field(11, lambda p: p.replace("s201", "s203")))
mutate("applyrc", "apply k rec2 2 1 1 1 ", field(9, lambda p: "1.2"))
mutate("applycode", "apply k rec3 3 1 1 1 ", field(11, lambda p: p.replace("crec3", "crec1")))
mutate("applyfrc", "apply k rec2 2 1 2 1 ", field(10, lambda p: "2"))
mutate("applyorder", "apply n ov2 2 0 1 11 ", field(7, lambda p: p.replace("ov2@1", "ov2@0")))
mutate("applyscalar", "apply k - ", field(8, lambda p: "-"))
# an application to no arguments (lean_apply_n's unreachable case), and
# a big result whose limb pointer is its own address
def zeroargs(l):
    p = l.split(" "); p[6] = "0"; p[8] = "-"; return " ".join(p)
mutate("applyzero", "apply n - 0 0 1 2 ", zeroargs)
def limbself(p):
    a, bs, ls, ops = p.split(":")
    return a + ":" + bs[:32] + int(a[1:], 16).to_bytes(8, "little").hex() + bs[48:] + ":" + ls + ":" + ops
# a result whose limbs are a live operand's (equal values: 1 * 2^64)
def limbalias(p):
    a, bs, ls, ops = p.split(":")
    d = int(ops.split(",")[0].split(".")[0], 16)
    return a + ":" + bs[:32] + d.to_bytes(8, "little").hex() + bs[48:] + ":" + ls + ":" + ops
# the input closure freed twice where the closure ovm returned is freed
mutate("applyrefree", "apply n ovm 11 0 1 12 ", field(8, lambda p: p.replace("r.18", "0.18")))
mutate("numlimbptr", "num n bmul 5 18446744073709551616 ", field(5, limbself))
mutate("numlimbalias", "num n bmul 1 18446744073709551616 ", field(5, limbalias))
PY
for m in survivor order size unfreed copybytes elemcount fobj sibling noercs ensurecap reuse \
    srcbyte srcelem mtelems truncate move numlimb numbool numrc numsign \
    applyfree applyargs applyfix applyrc applycode applyfrc applyorder applyscalar \
    applyzero applyrefree numlimbptr numlimbalias; do
  if .lake/build/bin/contractcheck "$work/cmut-$m.txt" >/dev/null 2>&1; then
    echo "contracts self-test: the $m mutation was not reported"; exit 1
  fi
done
# A raw word in a surviving array argument equal to a node's checker
# address must be reported, not taken for that node.
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -DMUTATE_RAWSLOT -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-raw.o"
"$tc/bin/leanc" "$work/contracts-raw.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts-raw"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-raw" > "$work/contracts-raw.txt"
cmp -s "$work/contracts.txt" "$work/contracts-raw.txt" && { echo "contracts self-test: the raw-slot mutation changed nothing"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-raw.txt" >/dev/null 2>&1; then
  echo "contracts self-test: the raw-slot mutation was not reported"; exit 1
fi
# A result that takes over its operand's original limb block (the two
# exchange blocks after the call) must be reported: the operand blocks
# are recorded before the call.
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -DMUTATE_LIMBSWAP -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-sw.o"
"$tc/bin/leanc" "$work/contracts-sw.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts-sw"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-sw" > "$work/contracts-sw.txt"
cmp -s "$work/contracts.txt" "$work/contracts-sw.txt" && { echo "contracts self-test: the limb-swap mutation changed nothing"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-sw.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a result in its operand's original limbs was not reported"; exit 1
fi
# apfrees without its allocation-order guard must fail its synthetic test.
"$cc" -std=c17 -fPIC -O1 -DNDEBUG -DMUTATE_NOGUARD -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-ng.o"
"$tc/bin/leanc" "$work/contracts-ng.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts-ng"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-ng" > "$work/contracts-ng.txt"
if .lake/build/bin/contractcheck "$work/contracts-ng.txt" >/dev/null 2>&1; then
  echo "contracts self-test: apfrees without its guard was not reported"; exit 1
fi
# A change to m_rc alone must not matter: representations never read it.
"$check" "$work/mut-rc-only.txt" >/dev/null || { echo "fixtures self-test: an m_rc change was reported"; exit 1; }
echo "fixtures self-test: corruptions and contract mutations reported, m_rc ignored"
