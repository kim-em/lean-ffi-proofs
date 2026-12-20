#!/usr/bin/env bash
# The runtime fixtures (PLAN.md, *Testing*): compile fixtures/Values.lean
# with the pinned `lean -c`, build it and fixtures/dump.c against the
# pinned toolchain's lean.h, link with the toolchain's leanc (its runtime,
# Init and Lean libraries), run the dumper, and check its dump with
# `fixturecheck`. Then check that `fixturecheck` rejects corrupted dumps.
#
# The host C compiler ($CC, default cc) compiles, with GNU C17 (the
# extern profile's dialect, PLAN.md) and -DNDEBUG: the dumper needs libc,
# which the toolchain's bundled clang has no headers for, and the C a
# downstream project compiles against lean.h is compiled by its own host
# compiler too. The layout facts these fixtures rely on (offsets, header
# bit-fields, sizes) are the x86-64 and AArch64 System V ABI's, which
# every supported compiler shares; scripts/layout-check.sh checks
# `Layout`'s constants against lean.h with the toolchain's clang under
# the extern profile's flags, and with the host's clang and gcc.
#
# The scalar ABI fixtures pass every builtin scalar type unboxed across
# an `@[export]` and an `@[extern]` boundary, in both directions, and
# check each C value against its `LeanRepr.repr` (dump.c's `abi` records
# and `abi_*` fixtures, FixtureCheck's `Abi`).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
cc=${CC:-cc}
work=$(mktemp -d -p /var/tmp lean-object-model-fixtures.XXXXXX); trap 'rm -rf "$work"' EXIT
(cd fixtures && TMPDIR="$work" "$tc/bin/lean" -c "$work/Values.c" Values.lean)
# The derived types: Values.lean's copy is the tests' (the instances are
# derived there).
# And the scalar ABI fixtures' boundary values.
block() { sed -n "/^-- BEGIN $2\$/,/^-- END $2\$/p" "$1"; }
for b in "derived types" "scalar values"; do
  cmp -s <(block fixtures/Values.lean "$b") <(block tests/LeanObjectModelTests/DeriveTypes.lean "$b") &&
    [ -n "$(block fixtures/Values.lean "$b")" ] ||
    { echo "fixtures: the $b in Values.lean and DeriveTypes.lean differ"; exit 1; }
done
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
         "SHAPE_BIG": (3, 0, 0, 12), "TREE_LEAF": (0, 0, 0, 1), "TREE_NODE": (1, 2, 0, 4),
         "ALLSCALARS": (0, 1, 2, 47)}
paths = {"lean_fx_rec": ["REC"], "lean_fx_shapes": ["SHAPE_CIRCLE", "SHAPE_RECT", "SHAPE_BIG"],
         "lean_fx_shape_lit": ["SHAPE_CIRCLE", "SHAPE_RECT", "SHAPE_BIG"],
         "lean_fx_tree": ["TREE_LEAF", "TREE_NODE"], "lean_fx_scalars": ["ALLSCALARS"]}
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
# The scalar ABI fixtures: for each builtin scalar type `t`, the C type
# the compiler gives it must be the same in `lean_fx_ret_t`'s result,
# `lean_fx_arg_t`'s parameter, and `lom_fx_ext_t`'s parameter and result
# (the `@[extern]` declaration Values.c emits); the other functions pass
# objects. That type becomes ABI_T_t in abi_types.h, with which dump.c
# declares and defines these functions, so dump.c's C agrees with the
# compiler's. The AbiVal kind dump.c records is that C type's
# (`_Generic`), and `fixturecheck` checks `LeanRepr.repr` at that kind.
protos = {}
for l in src:
    m = re.match(r"(?:LEAN_EXPORT )?([\w\* ]+?)\s*\b(lean_fx_(?:ret|arg|via|len)|lom_fx_ext)_(\w+)\(([^()]*)\);$", l)
    if m: protos.setdefault(m.group(3), {})[m.group(2)] = (m.group(1).strip(), m.group(4).strip())
order = re.findall(r"^LEAN_EXPORT [\w\* ]+? lean_fx_ret_(\w+)\([^()]*\);$", "\n".join(src), re.M)
obj = "lean_object*"
with open(f"{work}/abi_types.h", "w") as f:
    for t in order:
        p = protos.get(t, {})
        if sorted(p) != ["lean_fx_arg", "lean_fx_len", "lean_fx_ret", "lean_fx_via", "lom_fx_ext"]:
            print(f"fixtures: the scalar ABI functions of {t} in Values.c are {sorted(p)}"); bad = 1; continue
        ty = p["lean_fx_ret"][0]
        want = {"lean_fx_ret": (ty, obj), "lean_fx_arg": (obj, ty), "lom_fx_ext": (ty, ty),
                "lean_fx_via": (obj, obj), "lean_fx_len": (obj, obj)}
        for k, v in want.items():
            if p[k] != v: print(f"fixtures: {k}_{t} is {p[k]} in Values.c, not {v}"); bad = 1
        f.write(f"#define ABI_T_{t} {ty}\n")
    f.write("#define ABI_TYPES(X) " + " ".join(f"X({t})" for t in order) + "\n")
if len(order) != 15: print(f"fixtures: {len(order)} scalar ABI types in Values.c, not 15"); bad = 1
# dump.c records a 4-byte scalar area for the Float32 boxes these build
# (`note_box`, `lean_f32`): each must box with `lean_box_float32` (whose
# request, sizeof(float), the script checks in lean.h), and allocate no
# scalar constructor of its own.
for f in ["lean_fx_arg_float32", "lean_fx_via_float32", "lean_fx_f32"]:
    body = funcs.get(f, "")
    if "lean_box_float32(" not in body or re.search(r"lean_alloc_ctor\(\d+, 0, ", body):
        print(f"fixtures: {f} does not box its Float32 with lean_box_float32 alone"); bad = 1
sys.exit(bad)
PY
python3 -I "$work/sizes.py" "$work"
awk '/^static inline lean_obj_res lean_box_float32\(float v\) \{$/,/^}$/' "$tc/include/lean/lean.h" |
  grep -qF 'lean_alloc_ctor(0, 0, sizeof(float));' ||
  { echo "fixtures: lean.h's lean_box_float32 does not allocate sizeof(float) scalar bytes"; exit 1; }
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
# And with a scalar ABI function whose C type disagrees with the others'.
mkdir "$work/mut-abi"
sed 's/^LEAN_EXPORT lean_object\* lean_fx_arg_i16(uint16_t);$/LEAN_EXPORT lean_object* lean_fx_arg_i16(uint32_t);/' "$work/Values.c" > "$work/mut-abi/Values.c"
cmp -s "$work/Values.c" "$work/mut-abi/Values.c" && { echo "fixtures self-test: the ABI type mutation changed nothing"; exit 1; }
if out=$(python3 -I "$work/sizes.py" "$work/mut-abi"); then
  echo "fixtures self-test: a wrong parameter type of lean_fx_arg_i16 was not reported"; exit 1
fi
grep -qF "fixtures: lean_fx_arg_i16 is ('lean_object*', 'uint32_t') in Values.c, not ('lean_object*', 'uint16_t')" <<<"$out" ||
  { echo "fixtures self-test: the wrong type of lean_fx_arg_i16 was not the report"; echo "$out"; exit 1; }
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
"$cc" -std=gnu17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -I"$work" -c fixtures/dump.c -o "$work/dump.o"
"$cc" -std=gnu17 -fPIC -O1 -DNDEBUG -I"$tc/include" -c "$work/Values.c" -o "$work/Values.o"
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
# A big number's digits: a flipped digit byte, an extra zero digit (an
# unnormalized `BigNat`, capacity and extent grown to hold it), and a
# negative `Int` without its sign byte (which is then the positive one).
def objline(name, fixture, f):
    out, cur, done = [], None, False
    for l in lines:
        if l.startswith("fixture"): cur = l.split()[1]
        if not done and l.startswith("obj") and cur == fixture:
            l = " ".join(f(l.split())); done = True
        out.append(l)
    assert done, fixture
    open(f"{work}/mut-{name}.txt", "w").write("\n".join(out))
def word(b, i): return int.from_bytes(bytes.fromhex(b[2 * i:2 * i + 16]), "little")
def setword(b, i, v): return b[:2 * i] + v.to_bytes(8, "little").hex() + b[2 * i + 16:]
def topdigit(p):
    b = p[4]; size = word(b, 8) + 8; cap = max(word(b, 16), size)
    p[2] = "%x" % (24 + cap); p[4] = setword(setword(b, 8, size), 16, cap) + "00" * 8; return p
def nosign(p):
    b = p[4]; assert b[-2:] == "01", b
    p[4] = setword(b, 8, word(b, 8) - 1)[:-2]; return p
mutate("digit", "nat_big_cstr", lambda b: b[:-2] + "%02x" % (int(b[-2:], 16) ^ 1))
objline("topdigit", "nat_big_u64", topdigit)
objline("nosign", "int_big_neg", nosign)
# The scalar ABI: a returned Int16's bits off by one, an @[extern]
# argument recorded at a wider kind (same bits), an entry missing, the
# quiet NaN recorded as +inf, a value returned by the @[extern] function
# boxed as another entry, and an Int64 field of the AllScalars
# constructor (scalar offset 24, after the header and the Unit field:
# byte 40) with a byte flipped.
def abirec(name, line, f):
    out = [l if l != line else f(l) for l in lines]
    assert out != lines, name
    open(f"{work}/mut-{name}.txt", "w").write("\n".join(x for x in out if x is not None))
abirec("abi-bits", "abi ret i16 4 u16 7fff", lambda l: l[:-1] + "e")
abirec("abi-kind", "abi ext u8 3 u8 7f", lambda l: l.replace(" u8 7f", " u16 7f"))
abirec("abi-missing", "abi ext char 9 u32 10ffff", lambda l: None)
abirec("abi-nan", "abi ret float 9 f64 7ff8000000000000", lambda l: l.replace("7ff8", "7ff0"))
def via(b):
    assert b[16:32] == "0100000000000000", b  # box(0), u32s[0]
    return b[:16] + "03" + b[18:]
mutate("abi-via", "abi_via_u32_6", via)
mutate("abi-field", "abi_scalars_5", lambda b: b[:80] + "%02x" % (int(b[80:82], 16) ^ 1) + b[82:])
# And a signalling NaN C passed recorded as the canonical one, a record
# with its index or its bits left empty, and an inbound record of a type
# C does not pass by its bits.
abirec("abi-in", "abi in float 0 f64 7ff4000000000001", lambda l: l.replace("7ff4000000000001", "7ff8000000000000"))
abirec("abi-noindex", "abi ret u8 0 u8 0", lambda l: "abi ret u8  u8 0")
abirec("abi-nobits", "abi ret u8 0 u8 0", lambda l: "abi ret u8 0 u8 ")
abirec("abi-inty", "abi in float 0 f64 7ff4000000000001", lambda l: l + "\nabi in u8 0 u8 0")
PY
for m in payload size cssz pointer tag rec-tag nul scalar digit topdigit nosign; do
  if "$check" "$work/mut-$m.txt" >/dev/null 2>&1; then
    echo "fixtures self-test: the $m corruption was not reported"; exit 1
  fi
done
# The scalar ABI's corruptions, each with the report it must cause.
while IFS='|' read -r m want; do
  if out=$("$check" "$work/mut-$m.txt" 2>&1); then
    echo "fixtures self-test: the $m corruption was not reported"; exit 1
  fi
  grep -qF "$want" <<<"$out" || { echo "fixtures self-test: the $m corruption did not report $want"; echo "$out"; exit 1; }
done <<'EOF2'
abi-bits|scalar ABI: ret i16 4: LeanObjectModel.AbiVal.u16 32766 does not represent its entry
abi-kind|scalar ABI: ext u8 3: LeanObjectModel.AbiVal.u16 127 does not represent its entry
abi-missing|scalar ABI: ext char: entries
abi-nan|scalar ABI: ret float 9: LeanObjectModel.AbiVal.f64 9218868437227405312 does not represent its entry
abi-via|abi_via_u32_6 does not represent its expected value
abi-field|abi_scalars_5 does not represent its expected value
abi-in|scalar ABI: in float 0: C passed f64 7ff8000000000000, not its test vector
abi-noindex|bad abi line
abi-nobits|bad abi line
abi-inty|scalar ABI: in u8 0: C passes only floats by their bits
EOF2
# The contract fixtures: runtime calls against the contracts.
"$cc" -std=gnu17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts.o"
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
def mutate(name, prefix, f, pred=lambda l: True):
    out, done = [], False
    for l in lines:
        if not done and l.startswith(prefix) and pred(l):
            m = f(l); assert m != l, name; l = m; done = True
        out.append(l)
    assert done, name
    open(f"{work}/cmut-{name}.txt", "w").write("\n".join(out))
def mutate_all(name, pred, f):
    out, n = [], 0
    for l in lines:
        if pred(l):
            m = f(l); assert m != l, name; n += 1
            if m is None: continue
            l = m
        out.append(l)
    assert n > 0, name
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
# Big numbers (RES mADDR:BYTES:KIND, then OPS and FREES): a result digit
# flipped, a comparison's answer flipped, a fresh result's count, its
# capacity below its size, its element size 8, a fresh result claimed to
# be its operand, a fresh result at its operand's address, a shared
# remainder without its increment, an operand's count changed by a fresh
# result and by a comparison, a count in the sticky-drop band moved up,
# a zero divisor's quotient with a free (a temporary) and its remainder
# fresh rather than the dividend
def res(g):
    def f(p):
        a, bs, k = p.split(":"); return ":".join(g(a, bs, k))
    return f
mutate("numdigit", "num n badd 1267650600228229401496703205381 ",
       field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("numbool", "num n beq 9223372036854775808 9223372036854775808 ", field(5, lambda p: "b0"))
mutate("numrc", "num n bmul 5 18446744073709551616 ",
       field(5, res(lambda a, bs, k: (a, "02" + bs[2:], k))))
def lowcap(a, bs, k):
    size = int.from_bytes(bytes.fromhex(bs[16:32]), "little")
    return (a, bs[:32] + (size - 1).to_bytes(8, "little").hex() + bs[48:], k)
mutate("numcap", "num n bmul 5 18446744073709551616 ", field(5, res(lowcap)))
mutate("numesz", "num n u64 18446744073709551615 ",
       field(5, res(lambda a, bs, k: (a, bs[:12] + "08" + bs[14:], k))))
mutate("numclaim", "num n badd 1267650600228229401496703205381 ",
       field(5, res(lambda a, bs, k: (a, bs, "a0"))))
def atop(l):
    p = l.split(" "); a, bs, k = p[5].split(":")
    p[5] = ":".join(["m" + p[6].split(",")[-1].split(".")[1], bs, k]); return " ".join(p)
mutate("numalias", "num n bmul 1 18446744073709551616 ", atop)
def noinc(l):
    p = l.split(" "); a, bs, k = p[5].split(":")
    assert k == "a0", k
    o = p[6].split(","); i, d, e, rb, ra = o[0].split(".")
    o[0] = ".".join([i, d, e, rb, rb]); p[6] = ",".join(o)
    p[5] = ":".join([a, (int(rb) % 2 ** 32).to_bytes(4, "little").hex() + bs[8:], k])
    return " ".join(p)
mutate("numnoinc", "num n bmod 18446744073709551616 340282366920938463463374607431768211456 ", noinc)
def oprc(p, d=1):
    o = p.split(","); i, a, e, rb, ra = o[0].split(".")
    o[0] = ".".join([i, a, e, rb, str(int(ra) + d)]); return ",".join(o)
mutate("numoprc", "num n badd 1267650600228229401496703205381 18446744073709551616 ", field(6, oprc))
mutate("numcmprc", "num n blt 18446744073709551616 340282366920938463463374607431768211456 ",
       field(6, lambda p: oprc(p, -1)))
stickydrop = str(-2 ** 31 + 0x20000000)
mutate("numsticky", "num n blt 18446744073709551616 340282366920938463463374607431768211456 ",
       field(6, lambda p: oprc(p, 2)), lambda l: ("." + stickydrop + ".") in l)
mutate("numzerofree", "num n bdiv 340282366920938463463374607431768211456 0 ", field(7, lambda p: "1"))
# a zero divisor's remainder fresh: at an address apart from the
# dividend, count 1, the dividend's count unchanged, so that only the
# zero-divisor rule rejects it
def zeronew(l):
    p = l.split(" "); a, bs, k = p[5].split(":")
    assert k == "a0", k
    i, d, e, rb, ra = p[6].split(".")
    p[5] = ":".join(["m%x" % (int(d, 16) + 0x100000), "01000000" + bs[8:], "new"])
    p[6] = ".".join([i, d, e, rb, rb])
    return " ".join(p)
mutate("numzeronew", "num n bmod 340282366920938463463374607431768211456 0 ", zeronew)
# a big operand's snapshot dropped from the records of big equalities
mutate_all("numnoops", lambda l: l.startswith(("num n beq ", "num i beq ")) and l.split(" ")[6] != "-",
           field(6, lambda p: "-"))
# the sticky-band records: every boxed difference deleted, or every
# shared remainder whose dividend shows only the result's increment (the
# divisor's drift left in place)
def inband(rc): return -2 ** 31 + 0x10000000 < rc < -2 ** 30
def opsof(l): return [o.split(".") for o in l.split(" ")[6].split(",")] if l.split(" ")[6] != "-" else []
mutate_all("numstickysub", lambda l: l.startswith("num n bsub ") and l.split(" ")[5].startswith("s")
           and any(inband(int(o[3])) for o in opsof(l)), lambda l: None)
def onlyinc(l):
    p = l.split(" "); a, bs, k = p[5].split(":")
    o = p[6].split(","); i, d, e, rb, ra = o[0].split(".")
    ra = str(int(rb) - 1); o[0] = ".".join([i, d, e, rb, ra]); p[6] = ",".join(o)
    p[5] = ":".join([a, (int(ra) % 2 ** 32).to_bytes(4, "little").hex() + bs[8:], k])
    return " ".join(p)
mutate_all("numstickymod", lambda l: l.startswith(
               "num n bmod 18446744073709551616 340282366920938463463374607431768211456 m")
           and l.split(" ")[5].endswith(":a0") and inband(int(opsof(l)[0][3]))
           and int(opsof(l)[0][4]) != int(opsof(l)[0][3]) - 1, onlyinc)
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
# an application to no arguments (lean_apply_n's unreachable case)
def zeroargs(l):
    p = l.split(" "); p[6] = "0"; p[8] = "-"; return " ".join(p)
mutate("applyzero", "apply n - 0 0 1 2 ", zeroargs)
# the input closure freed twice where the closure ovm returned is freed
mutate("applyrefree", "apply n ovm 11 0 1 12 ", field(8, lambda p: p.replace("r.18", "0.18")))
PY
for m in survivor order size unfreed copybytes elemcount fobj sibling noercs ensurecap reuse \
    srcbyte srcelem mtelems truncate move numdigit numbool numrc numcap numesz numclaim \
    numalias numnoinc numoprc numcmprc numsticky numzerofree numzeronew numnoops numstickysub numstickymod \
    applyfree applyargs applyfix applyrc applycode applyfrc applyorder applyscalar \
    applyzero applyrefree; do
  if .lake/build/bin/contractcheck "$work/cmut-$m.txt" >/dev/null 2>&1; then
    echo "contracts self-test: the $m mutation was not reported"; exit 1
  fi
done
# A raw word in a surviving array argument equal to a node's checker
# address must be reported, not taken for that node.
"$cc" -std=gnu17 -fPIC -O1 -DNDEBUG -DMUTATE_RAWSLOT -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-raw.o"
"$tc/bin/leanc" "$work/contracts-raw.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts-raw"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-raw" > "$work/contracts-raw.txt"
cmp -s "$work/contracts.txt" "$work/contracts-raw.txt" && { echo "contracts self-test: the raw-slot mutation changed nothing"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-raw.txt" >/dev/null 2>&1; then
  echo "contracts self-test: the raw-slot mutation was not reported"; exit 1
fi
# A product that is its operand (lean_nat_big_mul(1, 2^64) returning the
# operand with one more reference, a sharing its contract does not allow)
# must be reported: the dumper recognizes the operand by its address.
"$cc" -std=gnu17 -fPIC -O1 -DNDEBUG -DMUTATE_SHARE -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-sh.o"
"$tc/bin/leanc" "$work/contracts-sh.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts-sh"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-sh" > "$work/contracts-sh.txt"
cmp -s "$work/contracts.txt" "$work/contracts-sh.txt" && { echo "contracts self-test: the sharing mutation changed nothing"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-sh.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a product that is its operand was not reported"; exit 1
fi
# apfrees without its allocation-order guard must fail its synthetic test.
"$cc" -std=gnu17 -fPIC -O1 -DNDEBUG -DMUTATE_NOGUARD -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-ng.o"
"$tc/bin/leanc" "$work/contracts-ng.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -o "$work/contracts-ng"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-ng" > "$work/contracts-ng.txt"
if .lake/build/bin/contractcheck "$work/contracts-ng.txt" >/dev/null 2>&1; then
  echo "contracts self-test: apfrees without its guard was not reported"; exit 1
fi
# A change to m_rc alone must not matter: representations never read it.
"$check" "$work/mut-rc-only.txt" >/dev/null || { echo "fixtures self-test: an m_rc change was reported"; exit 1; }
echo "fixtures self-test: corruptions and contract mutations reported, m_rc ignored"
