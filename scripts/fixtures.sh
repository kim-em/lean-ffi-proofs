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
# contracts.c writes its compaction files here, removed with it
export CONTRACTS_WORK="$work"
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
         "ALLSCALARS": (0, 1, 2, 47),
         # IO.Error (LeanObjectModel.Repr.IOError): with a filename, with an
         # errno code only, and userError
         "IOERR_FILE": (0, 2, 0, 4), "IOERR_CODE": (2, 1, 0, 4), "IOERR_NOFILE": (11, 2, 0, 4),
         "IOERR_USER": (18, 1, 0, 0)}
paths = {"lean_fx_rec": ["REC"], "lean_fx_shapes": ["SHAPE_CIRCLE", "SHAPE_RECT", "SHAPE_BIG"],
         "lean_fx_shape_lit": ["SHAPE_CIRCLE", "SHAPE_RECT", "SHAPE_BIG"],
         "lean_fx_tree": ["TREE_LEAF", "TREE_NODE"], "lean_fx_scalars": ["ALLSCALARS"],
         "lean_fx_io_errs": ["IOERR_FILE", "IOERR_CODE", "IOERR_NOFILE", "IOERR_USER"]}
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
# `BaseIO`, `EIO` and `IO` exports (`LeanObjectModel.Repr.IO`): declared
# with no world parameter, a `BaseIO` one returning its value's C type.
sigs = {"lean_fx_base_usize": "size_t lean_fx_base_usize(size_t)",
        "lean_fx_base_u64": "uint64_t lean_fx_base_u64(lean_object*)",
        "lean_fx_base_opt": "lean_object* lean_fx_base_opt(lean_object*)",
        "lean_fx_eio": "lean_object* lean_fx_eio(lean_object*)",
        "lean_fx_io_u64": "lean_object* lean_fx_io_u64(lean_object*)",
        "lean_fx_io_noarg": "lean_object* lean_fx_io_noarg()",
        "lean_fx_io_errs": "lean_object* lean_fx_io_errs(lean_object*)",
        "lean_fx_io_missing": "lean_object* lean_fx_io_missing(lean_object*)"}
for f, sig in sigs.items():
    decls = [l for l in src if re.match(rf"LEAN_EXPORT \S+ {f}\(.*\);$", l)]
    if decls != [f"LEAN_EXPORT {sig};"]:
        print(f"fixtures: {f} is declared as {decls} in Values.c, not {sig}"); bad = 1
    # and defined so: in C, the declaration `f()` does not fix the
    # parameter count; the definition does (parameter names dropped)
    defs = [l for l in src if re.match(rf"LEAN_EXPORT \S+ {f}\(.*\)\{{$", l)]
    def tys(l):
        ps = l[l.index("(") + 1:l.rindex(")")]
        return [] if not ps else [p.rsplit(" ", 1)[0] for p in ps.split(", ")]
    if len(defs) != 1 or defs[0][:defs[0].index("(")] != f"LEAN_EXPORT {sig[:sig.index('(')]}" \
            or tys(defs[0]) != tys(sig):
        print(f"fixtures: {f} is defined as {defs} in Values.c, not {sig}"); bad = 1
sys.exit(bad)
PY
python3 -I "$work/sizes.py" "$work"
# `IO.Error`'s constructor functions in the runtime (`lean_mk_io_*`, which
# the runtime's C calls, `lean_decode_io_error` included): the C the
# pinned compiler emits for the toolchain's own `Init/System/IOError.lean`
# (the source libInit is built from). Each must allocate its constructor
# with the derived layout (`LeanObjectModel.Repr.IOError`: tag, object
# fields, a 4-byte scalar area with an errno code), store its `uint32_t`
# parameter at scalar offset 0, and return that object; `lean_mk_io_error_eof`
# returns `lean_box(17)`. The dumper's `note_ioerr` relies on these sizes.
mkdir "$work/ioerror"
(cd "$tc/src/lean" && TMPDIR="$work" "$tc/bin/lean" --root=. -c "$work/ioerror/IOError.c" Init/System/IOError.lean)
cat > "$work/ioerror.py" <<'PY'
import re, sys
src = open(sys.argv[1]).read().split("\n")
file_ = {"already_exists_file": 0, "interrupted": 10, "no_file_or_directory": 11,
         "invalid_argument_file": 12, "permission_denied_file": 13, "resource_exhausted_file": 14,
         "inappropriate_type_file": 15, "no_such_thing_file": 16}
code = {"already_exists": 0, "other_error": 1, "resource_busy": 2, "resource_vanished": 3,
        "unsupported_operation": 4, "hardware_fault": 5, "unsatisfied_constraints": 6,
        "illegal_operation": 7, "protocol_error": 8, "time_expired": 9, "invalid_argument": 12,
        "permission_denied": 13, "resource_exhausted": 14, "inappropriate_type": 15, "no_such_thing": 16}
# a constructor declaring a filename field has two object fields
two = {0, 10, 11, 12, 13, 14, 15, 16}
want = {f"lean_mk_io_error_{n}": (c, 2 if c in two else 1, 4) for d in (file_, code) for n, c in d.items()}
want["lean_mk_io_user_error"] = (18, 1, 0)
bad = 0
def body(f):
    for i, l in enumerate(src):
        m = re.match(rf"LEAN_EXPORT lean_object\* {f}\((.*)\)\{{$", l)
        if m:
            depth, j = 1, i + 1
            while depth > 0:  # to the function's own closing brace
                depth += src[j].count("{") - src[j].count("}"); j += 1
            return m.group(1), "\n".join(src[i + 1:j - 1])
    return None, None
# straight-line code only: no branch or jump the checks would not follow
def straight(b): return not re.search(r"\b(if|else|switch|goto|case)\b", b)
for f, (c, n, ss) in want.items():
    ps, b = body(f)
    if b is None: print(f"fixtures: no definition of {f} in IOError.c"); bad = 1; continue
    if not straight(b): print(f"fixtures: {f} branches in IOError.c"); bad = 1; continue
    allocs = [a for a in re.findall(r"(\w+) = lean_alloc_ctor\((\d+), (\d+), ([^;]*)\);", b)
              if (a[1], a[2], a[3]) != ("1", "1", "0")]  # `some filename`
    if [(a[1], a[2], a[3]) for a in allocs] != [(str(c), str(n), str(ss))]:
        print(f"fixtures: {f} allocates {[a[1:] for a in allocs]} in IOError.c, not {(c, n, ss)}"); bad = 1; continue
    x = allocs[0][0]
    u32 = [p.split()[1] for p in ps.split(", ") if p.startswith("uint32_t ")]
    stores = re.findall(r"lean_ctor_set_uint32\((\w+), ([^,]*), (\w+)\);", b)
    if stores != ([(x, f"sizeof(void*)*{n}", u32[0])] if ss else []) or len(u32) != (1 if ss else 0):
        print(f"fixtures: {f} stores {stores} in IOError.c"); bad = 1
    if re.findall(r"return (\w+);", b) != [x]:
        print(f"fixtures: {f} does not return its constructor"); bad = 1
_, b = body("lean_mk_io_error_eof")
if b is None or not straight(b) or "lean_alloc_ctor" in b or not re.search(r"(\w+) = lean_box\(17\);\nreturn \1;", b):
    print("fixtures: lean_mk_io_error_eof does not return lean_box(17)"); bad = 1
if len(want) != 24: print(f"fixtures: {len(want)} constructor functions"); bad = 1
sys.exit(bad)
PY
python3 -I "$work/ioerror.py" "$work/ioerror/IOError.c"
# Its self-test: one constructor function allocating an 8-byte scalar area.
sed 's/= lean_alloc_ctor(4, 1, 4);$/= lean_alloc_ctor(4, 1, 8);/' "$work/ioerror/IOError.c" > "$work/ioerror/mut.c"
cmp -s "$work/ioerror/IOError.c" "$work/ioerror/mut.c" && { echo "fixtures self-test: the IOError.c mutation changed nothing"; exit 1; }
if python3 -I "$work/ioerror.py" "$work/ioerror/mut.c" >/dev/null; then
  echo "fixtures self-test: a wrong scalar size in IOError.c was not reported"; exit 1
fi
# And one with a branch, which the check does not follow.
sed 's/^v___x_\([0-9]*\)_ = lean_alloc_ctor(4, 1, 4);$/if (v_osCode_0_) {}\n&/' "$work/ioerror/IOError.c" > "$work/ioerror/mut2.c"
cmp -s "$work/ioerror/IOError.c" "$work/ioerror/mut2.c" && { echo "fixtures self-test: the IOError.c branch mutation changed nothing"; exit 1; }
if python3 -I "$work/ioerror.py" "$work/ioerror/mut2.c" >/dev/null; then
  echo "fixtures self-test: a branch in IOError.c was not reported"; exit 1
fi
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
# And a `BaseIO` export with the world as a parameter.
mkdir "$work/mut-world"
sed 's/^LEAN_EXPORT size_t lean_fx_base_usize(size_t);$/LEAN_EXPORT size_t lean_fx_base_usize(size_t, lean_object*);/' "$work/Values.c" > "$work/mut-world/Values.c"
cmp -s "$work/Values.c" "$work/mut-world/Values.c" && { echo "fixtures self-test: the world mutation changed nothing"; exit 1; }
if python3 -I "$work/sizes.py" "$work/mut-world" >/dev/null; then
  echo "fixtures self-test: a world parameter of lean_fx_base_usize was not reported"; exit 1
fi
# And the nullary `IO` export defined with a world parameter (its
# declaration unchanged).
mkdir "$work/mut-world-def"
sed 's/^LEAN_EXPORT lean_object\* lean_fx_io_noarg(){$/LEAN_EXPORT lean_object* lean_fx_io_noarg(lean_object* v_w_){/' "$work/Values.c" > "$work/mut-world-def/Values.c"
cmp -s "$work/Values.c" "$work/mut-world-def/Values.c" && { echo "fixtures self-test: the world definition mutation changed nothing"; exit 1; }
if python3 -I "$work/sizes.py" "$work/mut-world-def" >/dev/null; then
  echo "fixtures self-test: a world parameter in the definition of lean_fx_io_noarg was not reported"; exit 1
fi
# The dumper calls them with the same types.
for d in 'uint8_t lean_fx_color(lean_object *);' 'uint64_t lean_fx_meters_raw(lean_object *);' \
    'size_t lean_fx_base_usize(size_t);' 'uint64_t lean_fx_base_u64(lean_object *);' \
    'lean_object *lean_fx_base_opt(lean_object *);' 'lean_object *lean_fx_eio(lean_object *);' \
    'lean_object *lean_fx_io_u64(lean_object *);' 'lean_object *lean_fx_io_noarg(void);' \
    'lean_object *lean_fx_io_errs(lean_object *);' 'lean_object *lean_fx_io_missing(lean_object *);'; do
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
# From the scratch directory: `lean_fx_io_missing` opens a relative path
# there, which does not exist.
(cd "$work" && "$work/dump" "$work") > "$work/dump.txt"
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
# An `EIO` result's tag flipped (`ok` read as `error`), and an `error`'s
# flipped to `ok`.
def io_tag(t):
    def f(b):
        assert b[12:16] == "01" + t, b  # m_other = 1, m_tag
        return b[:14] + ("01" if t == "00" else "00") + b[16:]
    return f
mutate("io-ok-tag", "io_eio_ok", io_tag("00"))
mutate("io-error-tag", "io_error", io_tag("01"))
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
# An `IO.Error`'s errno code changed in its high byte (`otherError`,
# code 0x1a2b3c46, the UInt32 at scalar offset 0, after the header and
# one object field: bytes 16-19), and an `alreadyExists`'s tag changed to
# `invalidArgument`'s (12), which has the same fields.
def ioerr_code(b):
    assert b[32:40] == "463c2b1a", b
    return b[:38] + "1b" + b[40:]
mutate("ioerr-code", "ioerr_other_error", ioerr_code)
def ioerr_tag(b):
    assert b[12:16] == "0200", b  # m_other = 2, m_tag = 0
    return b[:14] + "0c" + b[16:]
mutate("ioerr-tag", "ioerr_already_exists_file", ioerr_tag)
# The runtime's word size (the target-platform row): its one fixture line's
# scalar root, boxed 64 (0x81), rewritten to a boxed 32 (0x41).
nb = [i for i, l in enumerate(lines) if l.split()[:2] == ["fixture", "num_bits"]]
assert len(nb) == 1 and lines[nb[0]] == "fixture num_bits 81", nb
out = list(lines); out[nb[0]] = "fixture num_bits 41"
open(f"{work}/mut-numbits.txt", "w").write("\n".join(out))
PY
for m in payload size cssz pointer tag rec-tag io-ok-tag io-error-tag nul scalar digit topdigit nosign; do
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
ioerr-code|ioerr_other_error does not represent its expected value
ioerr-tag|ioerr_already_exists_file does not represent its expected value
numbits|num_bits does not represent its expected value
EOF2
# The contract fixtures: runtime calls against the contracts.
# Every operator new and new[] is wrapped: a marking may call only new[]
# (_Znam, its worklist's growth), and contracts.c fails on any other.
newwraps="-Wl,--wrap=_Znwm -Wl,--wrap=_ZnamRKSt9nothrow_t -Wl,--wrap=_ZnwmRKSt9nothrow_t"
newwraps+=" -Wl,--wrap=_ZnamSt11align_val_t -Wl,--wrap=_ZnwmSt11align_val_t"
newwraps+=" -Wl,--wrap=_ZnamSt11align_val_tRKSt9nothrow_t -Wl,--wrap=_ZnwmSt11align_val_tRKSt9nothrow_t"
# And mi_malloc and lean_alloc_small_object_core, whose blocks the
# fixture records for the bk and bkg records (the allocator's
# `AllocView.blocks`, contracts.c `blk_size`).
newwraps+=" -Wl,--wrap=mi_malloc -Wl,--wrap=lean_alloc_small_object_core"
# The allocator entry points the link reaches (ASSUMED-BACKING-C). Every
# archive of the toolchain's own (lib/lean) in leanc's link
# (`leanc --print-ldflags`) is read with nm, failing when nm cannot read
# one or finds no symbol in it, with a positive control (object.cpp's
# mi_malloc). Outside mimalloc.cpp.o, which defines mimalloc and Lean's
# small allocator, their only undefined mimalloc references are
# mi_malloc, mi_free and mi_free_size (wrapped: the block log above),
# mi_new_n (the runtime's C++ containers' storage, unlogged: a Lean
# object allocated there would fail its backing check) and mi_collect.
# So no other allocation or free entry point (mi_free_aligned, mi_cfree)
# escapes the log, and no resize entry point (mi_realloc, mi_expand,
# mi_rezalloc, mi_recalloc, mi_new_realloc and their variants), the only
# calls that could keep a block's address while changing its size, is
# called from outside mimalloc.cpp.o. Inside it, only its heap
# profiler's buffer code (on_snapshot, mi_pb_len_field,
# mi_pb_strings_intern: the profiler's own snapshot buffers) and the
# resize entry points themselves have a relocation against one; Lean's own code there
# (runtime/mimalloc.cpp, which calls mi_theap_malloc_small alone) is
# covered by the independent review, as a resize inlined into a caller
# leaves no relocation. libc's realloc is referenced only by
# libcadical.a, on cadical's own storage; a Lean object is a mimalloc
# block, which libc's realloc cannot take. Checked on x86-64 (the
# relocation scan's function list is this toolchain build's).
command -v nm >/dev/null && command -v objdump >/dev/null ||
  { echo "alloc scan: needs nm and objdump"; exit 1; }
link_libs=()
for l in $("$tc/bin/leanc" --print-ldflags | tr ' ' '\n' | sed -n 's/^-l//p'); do
  [ -f "$tc/lib/lean/lib$l.a" ] && link_libs+=("$tc/lib/lean/lib$l.a")
done
for l in leanrt leancpp Init; do
  [[ " ${link_libs[*]} " == *" $tc/lib/lean/lib$l.a "* ]] || { echo "alloc scan: lib$l.a not in leanc's link"; exit 1; }
done
# each archive's undefined references as `ARCHIVE:MEMBER: SYMBOL`
undef_refs() {
  local f
  for f in "$@"; do
    nm -A "$f" > "$work/nm.txt" 2>"$work/nm.err" || { echo "alloc scan: nm cannot read $f" >&2; return 1; }
    [ -s "$work/nm.txt" ] || { echo "alloc scan: no symbols in $f" >&2; return 1; }
    awk '$(NF-1) == "U" { print $1, $NF }' "$work/nm.txt"
  done
}
mi_allowed='^(mi_malloc|mi_free|mi_free_size|mi_new_n|mi_collect)$'
mi_bad() { awk -v ok="$mi_allowed" '$2 ~ /^_?mi_/ && $2 !~ ok' "$1"; }
libc_bad() { awk '$2 ~ /^(realloc|reallocf|reallocarray)$/ && $1 !~ /\/libcadical\.a:/' "$1"; }
undef_refs "${link_libs[@]}" > "$work/undef.txt"
grep -q "/libleanrt\.a:object\.cpp\.o: mi_malloc$" "$work/undef.txt" ||
  { echo "alloc scan: no positive control (object.cpp's mi_malloc)"; exit 1; }
found=$(mi_bad "$work/undef.txt"; libc_bad "$work/undef.txt")
[ -z "$found" ] || { echo "alloc scan: references outside the logged entry points:"; echo "$found"; exit 1; }
resize_sym='(mi_(realloc|reallocn|reallocf|reallocarr|reallocarray|rezalloc|recalloc|expand)|mi_new_(realloc|reallocn)|mi_heap_(realloc|reallocn|reallocf|rezalloc|recalloc)|_mi_heap_realloc_zero)'
resize_callers() {
  objdump -dr "$1" | awk -v re="$resize_sym" '
    /^[0-9a-f]+ <.*>:$/ { fn = $2 }
    /R_(X86_64|AARCH64)_/ { s = $NF; sub(/[-+]0x[0-9a-f]+$/, "", s)
      if (s ~ ("^" re "(_aligned(_at)?)?$") && fn !~ ("^<" re "(_aligned(_at)?)?>:$")) print fn }' | sort -u
}
(cd "$work" && "$tc/bin/llvm-ar" x "$tc/lib/lean/libleanrt.a" mimalloc.cpp.o)
callers=$(resize_callers "$work/mimalloc.cpp.o")
want='<_ZL11on_snapshotP13mi_profiler_s>:
<_ZL15mi_pb_len_fieldP11mi_pb_buf_tjPKvm>:
<_ZL20mi_pb_strings_internP15mi_pb_strings_tPKc>:'
[ "$callers" = "$want" ] || { echo "alloc scan: mimalloc.cpp.o's callers of a resize entry point:"; echo "$callers"; exit 1; }
# its self-test: an object calling mi_realloc, mi_free_aligned and libc's
# realloc is reported by each check, and a file nm cannot read fails
printf '%s\n' '#include <stddef.h>' 'void *mi_realloc(void *, size_t); void mi_free_aligned(void *, size_t);' \
  'void *realloc(void *, size_t);' \
  'void *rz(void *p) { mi_free_aligned(p, 16); return realloc(mi_realloc(p, 64), 8); }' > "$work/rz.c"
"$cc" -std=gnu17 -O1 -c "$work/rz.c" -o "$work/rz.o"
undef_refs "$work/rz.o" > "$work/undef-rz.txt"
[ "$(mi_bad "$work/undef-rz.txt" | awk '{print $2}' | sort | tr '\n' ' ')" = "mi_free_aligned mi_realloc " ] ||
  { echo "alloc scan self-test: rz's mimalloc references were not reported"; exit 1; }
[ "$(libc_bad "$work/undef-rz.txt" | awk '{print $2}')" = "realloc" ] ||
  { echo "alloc scan self-test: rz's realloc was not reported"; exit 1; }
[ "$(resize_callers "$work/rz.o")" = "<rz>:" ] ||
  { echo "alloc scan self-test: rz's call of mi_realloc was not found"; exit 1; }
if undef_refs "$work/rz.c" >/dev/null 2>&1; then
  echo "alloc scan self-test: a file nm cannot read was not reported"; exit 1
fi
# contracts.c is compiled with unwind tables: a caught failure's
# exception unwinds through its callbacks (mark_mt_fn, mark_per_fn) to
# the catching frame, which a host compiler defaulting to no tables
# would turn into std::terminate.
# And with -fexceptions, so that the operator new wrappers' depth
# cleanup runs when a refused request's exception unwinds through them.
# the catching frame of the markcaught records: C++ with no headers, so
# the toolchain's own clang compiles it (no host C++ compiler needed)
"$tc/bin/clang" -x c++ -std=c++17 -nostdinc++ -fPIC -fexceptions -O1 -Wall -Werror \
  -Wno-gcc-install-dir-libstdcxx -c fixtures/markcatch.cpp -o "$work/markcatch.o"
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts.o"
"$tc/bin/leanc" "$work/contracts.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts"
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
# Milestone 5's other entry points: a gcd shared with the wrong operand,
# a bitwise and claimed to be its operand, a shift's digit flipped, a
# huge right shift and a huge power of 1 answered otherwise, those
# answers and a scalar gcd with a free (they allocate nothing), a
# negation's and a conversion's digit flipped, a decimal string's digit,
# capacity below its NUL, and count 2, and a successor off by one
def a1to0(l):
    p = l.split(" "); a, bs, k = p[5].split(":"); assert k == "a1", k
    p[5] = ":".join([a, bs, "a0"]); return " ".join(p)
mutate("gcdop", "num n gcd 0 9223372036854775808 ", a1to0)
mutate("landshare", "num n bland 18446744073709551615 18446744073709551615 ",
       field(5, res(lambda a, bs, k: (a, bs, "a0"))))
mutate("shiftdigit", "num n bshiftl 1267650600228229401496703205381 130 ",
       field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("shiftrbig", "num n bshiftr 5 18446744073709551616 ", field(5, lambda p: "s3"))
mutate("powhuge", "num n pow 1 18446744073709551616 ", field(5, lambda p: "s1"))
mutate("powfree", "num n pow 1 18446744073709551616 ", field(7, lambda p: "1"))
mutate("gcdfree", "num n gcd 5 5 ", field(7, lambda p: "1"))
mutate("negdigit", "num i bneg 1267650600228229401496703205381 ",
       field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("cstrdigit", "num n cstr 1267650600228229401496703205381 ",
       field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("decdigit", "num n bdec 1267650600228229401496703205381 ",
       field(5, res(lambda a, bs, k: (a, bs[:-4] + flip(bs[-4:-2]) + bs[-2:], k))))
def deccap(a, bs, k):
    size = int.from_bytes(bytes.fromhex(bs[16:32]), "little")
    return (a, bs[:32] + (size - 1).to_bytes(8, "little").hex() + bs[48:], k)
mutate("deccap", "num n bdec 1267650600228229401496703205381 ", field(5, res(deccap)))
mutate("decrc", "num n bdec 1267650600228229401496703205381 ",
       field(5, res(lambda a, bs, k: (a, "02" + bs[2:], k))))
mutate("succ", "num n bsucc 5 ", field(5, lambda p: "sf"))
# Thunks: the closure slot left set, the call before an exclusive
# closure's release, the value not the code's result, lean_thunk_get_own
# without its increment, the thunk's count changed, a second get that
# calls again; lean_io_wait without the task's drop or the value's
# increment
mutate("thunkclo", "thunk g thr 1 1 ", field(8, lambda p: "40"))
mutate("thunkorder", "thunk g thr 1 1 ", field(5, lambda p: p.replace("thr@1", "thr@0")))
mutate("thunkval", "thunk g thc 1 1 ", field(7, lambda p: "?"))
mutate("thunkown", "thunk o thc 1 1 ", field(12, lambda p: "1"))
mutate("thunktrc", "thunk g thr 2 1 ", field(10, lambda p: "1"))
mutate("thunkagain", "thunk g thr 1 1 ", field(13, lambda p: "thr@0:.s1.0.1.1.1.-"))
mutate("iowaittrc", "iowait t 2 1 ", field(5, lambda p: "2"))
mutate("iowaitinc", "iowait t 2 1 ", field(6, lambda p: "1"))
# the slots seen by the code (the closure slot still set), a shared
# value's increment done as a single-threaded one, a task whose value is
# cleared by the wait; a free on the inline successor, negation and a
# huge right shift of a scalar; and a power of 2 by more than UINT_MAX
# (it panics), answered as for 0 and 1
mutate("thunkinside", "thunk g thr 1 1 ", field(14, lambda p: "0.40.-.h"))
# a shared closure dropped after its code ran
mutate("thunkreldrop", "thunk g thr 1 2 ", field(14, lambda p: "0.0.2.h"))
mutate("thunkinsidehdr", "thunk g thr 1 1 ", field(14, lambda p: "0.0.-.!"))
# a stuck thunk's fresh value marked multi-threaded (is_unshared as rc > 0)
mutate("thunkstuckmt", "thunk g thc -2147418112 1 ", field(12, lambda p: "-1"))
# a decimal string whose input and output are the same non-numeral
# (an underscore numeral, which String.toNat? accepts, in both the input
# and the string's bytes, of the same length)
def underscore(l):
    x = "340282366920938463463374607431768211456"; y = x[:34] + "_" + x[35:]
    return l.replace(x, y, 1).replace(x.encode().hex(), y.encode().hex(), 1)
mutate("decunderscore", "num n bdec 340282366920938463463374607431768211456 ", underscore)
# gcd(2^64, 2^128) claimed to share the 2^128 operand, the result's
# bytes kept and the increment moved to that operand
def wrongshare(l):
    p = l.split(" "); a, bs, k = p[5].split(":")
    o = [x.split(".") for x in p[6].split(",")]
    o[0][4] = o[0][3]; o[1][4] = str(int(o[1][3]) + 1)
    p[6] = ",".join(".".join(x) for x in o)
    p[5] = ":".join(["m" + o[1][1], (int(o[1][4]) % 2 ** 32).to_bytes(4, "little").hex() + bs[8:], "a1"])
    return " ".join(p)
mutate("gcdwrongshare", "num n gcd 18446744073709551616 340282366920938463463374607431768211456 m", wrongshare,
       lambda l: l.split(" ")[5].endswith(":a0"))
# the same for gcd(2^64, 3 * 2^64), whose operands have one extent: only
# the operand's value tells
mutate("gcdwrongvalue", "num n gcd 18446744073709551616 55340232221128654848 m", wrongshare,
       lambda l: l.split(" ")[5].endswith(":a0"))
# the long C numerals' records deleted (the 40-digit prefixes of the
# other coverage entries do not stand in for them)
mutate_all("cstrshort", lambda l: l.startswith(("num n cstr ", "num i cstr ")) and len(l.split(" ")[3]) > 1024,
           lambda l: None)
mutate_all("decshort", lambda l: l.startswith("num n bdec ") and len(l.split(" ")[3]) > 1024, lambda l: None)
# both slots of gcd(2^64, 2^128) at one address with the same counts
def alias(l):
    p = l.split(" "); o = [x.split(".") for x in p[6].split(",")]
    o[1][1:] = o[0][1:]; p[6] = ",".join(".".join(x) for x in o); return " ".join(p)
mutate("gcdaliasvalue", "num n gcd 18446744073709551616 340282366920938463463374607431768211456 m", alias,
       lambda l: l.split(" ")[5].endswith(":a0"))
# an owned cached read of a multi-threaded thunk without its increment
mutate("thunkmtinc", "thunkmt ", field(7, lambda p: "-1"))
mutate("thunkinsidefreed", "thunk g thr 1 2 ", field(14, lambda p: "0.0.F.h"))
mutate("iowaitmt", "iowait t -2 -1 ", field(6, lambda p: "0"))
mutate("iowaitkept", "iowait t 2 1 ", field(8, lambda p: "0"))
mutate("succfree", "num n succ 5 ", field(7, lambda p: "1"))
mutate("negfree", "num i neg -1 ", field(7, lambda p: "1"))
mutate("shiftrfree", "num n shiftr 5 18446744073709551616 ", field(7, lambda p: "1"))
def pow2(l):
    p = l.split(" "); p[3] = "2"; p[5] = "s5"; return " ".join(p)
mutate("powdomain", "num n pow 1 4294967296 ", pow2)
# a C numeral with a separator (outside the domain), a second get that
# increments the value, an io_wait that changes its string's bytes
mutate("cstrsep", "num n cstr 1267650600228229401496703205381 ",
       field(3, lambda p: "1_267650600228229401496703205381"))
mutate("thunkagainrc", "thunk g thc 1 1 ", field(13, lambda p: p[:-1] + "2"))
# the cached closure of another code, a second get that clears a slot
mutate("thunkshape", "thunk g thc 1 1 ", field(7, lambda p: p.replace("rec1", "rec2")))
mutate("thunkagainslots", "thunk g thr 1 1 ", field(13, lambda p: p.replace("-.0.1.1.", "-.0.1.0.")))
# an owned read of a forced thunk without its increment
mutate("thunkcachedown", "thunk g thc 1 1 ", field(15, lambda p: "1"))
mutate("thunkcachedword", "thunk g thr 1 1 ", field(15, lambda p: "?"))
# a milestone 5 operand outside the TempSafe counts
mutate("m5oprc", "num n bshiftr 5 18446744073709551616 ",
       field(6, lambda p: p.replace(".1.1", ".-1073741825.-1073741826")))
# the aliased gcd records removed
mutate_all("noaliasgcd", lambda l: l.startswith("num n gcd ") and l.split(" ")[3] == l.split(" ")[4]
           and len(l.split(" ")[6].split(",")) == 2
           and l.split(" ")[6].split(",")[0].split(".")[1] == l.split(" ")[6].split(",")[1].split(".")[1],
           lambda l: None)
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
# Applications with tagged-scalar captures, in one or two steps: the
# second step's arguments reordered after the first's, an
# under-application's closure of another code, the closure fix_args
# built not freed by the step that saturates it, or another block freed
# in its place, and two distinct captures swapped
mutate("apchainargs", "apchain k rec3 3 1 1 1 1 ", field(8, lambda p: p.replace(".s1.s203", ".s203.s1")))
mutate("apchainres", "apchain k rec3 3 0 1 1 1 ", field(11, lambda p: p.replace("crec3", "crec2")))
mutate("apchainfree", "apchain k rec3 3 1 1 1 1 ", field(9, lambda p: p.split(",")[0]))
mutate("apchainother", "apchain k rec3 3 1 1 1 1 ", field(9, lambda p: p.replace(",1.", ",?.")))
mutate("apchaincap", "apchain k rec3 3 2 1 1 0 ", field(8, lambda p: p.replace(".s101.s103.", ".s103.s101.")))
mutate("apchainfixcap", "apchain n recm 12 2 1 1 f ", field(8, lambda p: p.replace(".s101.s103.", ".s103.s101.")))
mutate("apchainfixnew", "apchain n recm 12 2 1 1 f ", field(8, lambda p: p.replace(".s101.s103.s1.", ".s1.s103.s1.")))
# Milestone 3: mi_malloc returning an unaligned block, a block over a
# live one (the 7-byte request at the 1-byte one's address), a null
# return that changed the frame, a call that freed, a zero-size block
# smaller than its reserved extent (miMallocExtent 0), and a block smaller than requested; mi_free_size of a
# raw block with another size, a raw block's free that frees a
# neighbour too, leaves the block in use, or writes a neighbour; a
# heartbeat that writes the frame; a panic that returns; lean_inc of an
# object to a count off by one, writing past m_rc, or writing the frame
mutate("mallocalign", "malloc 18 ", field(2, lambda p: "%x" % (int(p, 16) + 4)))
one = next(l for l in lines if l.startswith("malloc 1 ")).split(" ")[2]
mutate("mallocoverlap", "malloc 7 ", field(2, lambda p: one))
mutate("mallocnull", "malloc ffffffffffffffff ", field(5, lambda p: "0"))
mutate("mallocfree", "malloc 18 ", field(4, lambda p: "1"))
mutate("malloczero", "malloc 0 ", field(3, lambda p: "0"))
mutate("mallocsmall", "malloc 18 ", field(3, lambda p: "1"))
mutate("mifreesize", "mifree s 18 ", field(3, lambda p: "0.20"))
mutate("mifreetwice", "mifree f 18 ", field(3, lambda p: "0.-,1.-"))
mutate("mifreelife", "mifree f 18 ", field(4, lambda p: "1.1.1"))
mutate("mifreeframe", "mifree f 64 ", field(5, lambda p: "0"))
mutate("heartbeat", "heartbeat 1 ", field(3, lambda p: "0"))
mutate("panicreturn", "panic oom ", field(2, lambda p: "returned"))
mutate("incobjrc", "incobj 1 ", field(2, lambda p: "3"))
mutate("incobjbyte", "incobj 1 ", field(4, flip))
mutate("incobjframe", "incobj 1 ", field(6, lambda p: "0"))
# the RC runs: a count after an increment off by one, a cold deletion's
# frees in field order rather than the worklist's, external references
# the counts do not cover (only the accounting rejects it), a cycle
# freed, an increment in the sticky-drop band skipped; and a deletion
# graph whose survivor is referred to more often than its count (only
# the accounting rejects it)
def step(op, g):
    def f(l):
        p = l.split(" ")
        k = next(i for i, t in enumerate(p) if i > 3 and t.startswith(op + "/"))
        p[k] = g(p[k]); return " ".join(p)
    return f
mutate("rcafter", "rcrun c.1.0.n1,t.2.6 ", step("i0", lambda t: t.replace("/0:02000000", "/0:03000000")))
mutate("rcorder", "rcrun c.-1.0.n1.n2,", step("c0", lambda t: t.replace("c0/0.-,2.-,1.-/", "c0/0.-,1.-,2.-/")))
mutate("rcext", "rcrun c.1.0.n1,t.2.6 ", field(2, lambda p: "0.1,1.2"))
mutate("rccycle", "rcrun c.1.0.n1,c.2.0.n2,c.1.0.n1 ", step("d0", lambda t: "d0/0.-,1.-,2.-/-/-:0,1,2/1/-"))
# an increment's step with a node's block no longer in use, the frame
# changed, or a byte of a string's spare capacity written; a deletion's
# survivor whose field now refers to itself (counts unchanged)
mutate("rcinuse", "rcrun c.1.0.n1,t.2.6 ", step("i0", lambda t: t.replace("/0,1/-:-/1/", "/0/-:-/1/")))
mutate("rcframe", "rcrun c.1.0.n1,t.2.6 ", step("i0", lambda t: t.replace("/0,1/-:-/1/", "/0,1/-:-/0/")))
# an increment that leaves a block allocated, a string's spare byte
# recorded as part of its data, and a deletion whose root's block stays
# in use
mutate("rcdelta", "rcrun c.1.0.n1,t.2.6 ", step("i0", lambda t: t.replace("/0,1/-:-/1/", "/0,1/?:-/1/")))
mutate("rcbound", "rcrun c.1.0.n1,t.2.6 ", step("i0", lambda t: t.replace("686900:5a5a5a", "6869005a5a5b:-")))
mutate("delinuse", "del dec c.1.0.n1,c.2.0.n2,c.1.0.n1 ", field(6, lambda p: "0," + p))
# a deletion that frees a block outside the graph too, or writes the
# frame; an mi_malloc that leaves a second block allocated; a panic
# entry point that crashes
mutate("delview", "del dec c.1.0.n1,c.2.0.n2,c.1.0.n1 ", field(7, lambda p: "-:0,?"))
mutate("delframe", "del dec c.1.0.n1,c.2.0.n2,c.1.0.n1 ", field(8, lambda p: "0"))
mutate("mallocview", "malloc 18 ", field(6, lambda p: "r,?:-"))
mutate("ctortag", "ctor f3 3 1 ", field(1, lambda p: "f4"))
mutate_all("ctorbound", lambda l: l.startswith("ctor f3 ff 3ff "), lambda l: None)
mutate_all("ctorfields", lambda l: l.startswith("ctor 2 ff 0 "), lambda l: None)
mutate("panicsignal", "panic allocobject ", field(2, lambda p: "signal:11"))
mutate("rcspare", "rcrun c.1.0.n1,t.2.6 ", step("i0", lambda t: t.replace(":5a5a5a", ":5a5a5b")))
mutate("delbytes", "del dec c.1.0.n1,c.2.0.n2,c.1.0.n1 ",
       field(5, lambda p: p.replace("2:010000001000010000200000", "2:010000001000010000300000")))
mutate("rcsticky", "rcrun a.1.4.", step("i3", lambda t: t.replace(",3:04000090", ",3:05000090")))
def twice(l):
    # node 2 with a second field to node 1, in the graph and in its
    # recorded bytes (header and fields), so that only the accounting
    # sees node 1 referred to more often than its count
    p = l.split(" "); p[2] += ".n1"
    p[5] = p[5].replace("2:01000000100001000020000000000000", "2:010000001800020000200000000000000020000000000000")
    return " ".join(p)
mutate("delacct", "del dec c.1.0.n1,c.2.0.n2,c.1.0.n1 ", twice)
# Milestone 5: a completed thunk's get returning another word, freeing,
# or changing its value's bytes; a completed task's m_imp set (only
# `ObjAt` rejects it: before and after agree)
mutate("tgetres", "tget t 1 ", field(5, lambda p: "s11"))
mutate("tgetfree", "tget t 1 ", field(6, lambda p: "1.-"))
mutate("tgetvalue", "tget t 1 ", field(8, flip))
mutate("tgetframe", "tget t 1 ", field(9, lambda p: "0"))
def imp(l):
    p = l.split(" "); p[3] = p[3][:-16] + "0820000000000000"; p[7] = p[3]; return " ".join(p)
mutate("taskimp", "taskget s 1 ", imp)
# LeanObjectModel.BigNumMore: a digit of an overflowing word product, an
# exact quotient that is not the floor (12 / 5), a zero divisor's
# quotient with a free, an Int quotient rounded down (-12 / 5 is -2),
# modular powers with a wrong value (a modulus of 7, of 0), a bit length,
# trailing zeros (of 3 * 2^64, of -6), a size, a small hash, a sign, a
# conversion's digit, lean_int_to_int's word
mutate("omuldigit", "num n omul 18446744073709551615 18446744073709551615 ",
       field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("divxfloor", "num n divx 12 5 ", field(5, lambda p: "s7"))
mutate("divxfree", "num n bdivx 340282366920938463463374607431768211456 0 ", field(7, lambda p: "1"))
mutate("idivx", "num i divx -12 6 ", field(5, lambda p: "s5"))
mutate("powmod7", "num n powmod 5 3:7 ", field(5, lambda p: "s3"))
mutate("powmod0", "num n powmod 5 64:0 ", field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("log2", "num n log2 1267650600228229401496703205381 ", field(5, lambda p: "s3"))
mutate("tzbig", "num n tz 55340232221128654848 ", field(5, lambda p: "s83"))
mutate("tzint", "num i tz -6 ", field(5, lambda p: "s1"))
mutate("sizebig", "num n size 18446744073709551616 ", field(5, lambda p: "w8"))
mutate("hashsmall", "num n hash 5 ", field(5, lambda p: "w6"))
mutate("nonneg", "num i bnonneg -1267650600228229401496703205381 ", field(5, lambda p: "b1"))
mutate("btoint", "num i btoint 18446744073709551615 ", field(5, res(lambda a, bs, k: (a, flip(bs), k))))
mutate("inttoint", "num i inttoint -1 ", field(5, lambda p: "s1"))
# the owned conversions: a big Nat's Int with its count moved, a small
# Int's Nat not dropped, a last reference not freed, a fresh Int where
# the operand is returned, and the decimal literal's string kept, a
# non-literal's none for a literal, and a literal's value claimed by
# another constructor field
mutate("tointrc", "own toint 9223372036854775808 1 ", field(5, lambda p: "2"))
mutate("tonatdrop", "own btonat 9223372036854775807 2 ", field(5, lambda p: "2"))
mutate("tonatfree", "own btonat 9223372036854775807 1 ", field(5, lambda p: "1"))
mutate("tonatnew", "own tonat 18446744073709551616 2 ", field(4, lambda p: p.replace(":a0", ":new")))
mutate("deckeep", "own dec 30 2 ", field(5, lambda p: "2"))
mutate("decnone", "own dec 313261 2 ", field(2, lambda p: "313233"))
def decfield(p):
    a, cb, f = p.split(":", 2)
    return ":".join([a, cb[:16] + "d307" + cb[20:], "s7d3"])
mutate("decfield", "own dec 315f303030 2 ", field(4, decfield))
# Markings: lean_mark_mt walking past a shared child, a count at
# -LEAN_RC_STICKY_DROP negated instead of frozen, and lean_mark_persistent
# walking past a persistent child
mutate("markstop", "mark mt c.1.0.n1,c.-3.0.n2,", field(4, lambda p: p.replace("2.1", "2.-1")))
mutate("markfreeze", "mark mt c.1610612736.", field(4, lambda p: p.replace("0.-1879048192", "0.-1610612736")))
mutate("markper", "mark per c.1.0.n1.n2.n3,", field(4, lambda p: p.replace("5.1", "5.0")))
# ... a walk that skips a completed task's value, a node's bytes beyond
# its count changed, and a node freed
mutate("marktask", "mark mt r.1.0.n1,k.1.0.n2,", field(4, lambda p: p.replace("2.-1.1", "2.1.1")))
mutate("markbytes", "mark mt c.1.0.n1,c.-3.0.n2,", field(4, lambda p: p.replace("0.-1.1", "0.-1.0")))
mutate("markfree", "mark mt c.1.0.n1,c.-3.0.n2,", field(3, lambda p: p.replace("-", "1.10")))
# and malformed records: a field on a byte array, an untagged scalar
mutate("markbadfield", "mark mt c.1.0.n1.n2.s5,", field(2, lambda p: p.replace(",s.1.8", ",s.1.8.n9")))
mutate("markeven", "mark mt c.1.0.n1.n2.s5,", field(2, lambda p: p.replace(".s5,", ".s4,")))
# markings past the inline worklist: a growth request dropped, one of
# another size, one on a graph that fits, a node past the 16th push left
# unmarked; lean_mark_mt's reset at exactly -LEAN_RC_STICKY_DROP negated;
# a failed growth after which the call returned, and a failed growth the
# walk does not make
mutate("markreqdrop", "mark mt c.1.0.n1.s5.n1.s5.", field(5, lambda p: "100"))
mutate("markreqsize", "mark mt c.1.0.s3.s3.s3.", field(5, lambda p: "80"), lambda l: l.endswith(" 100"))
mutate("markreqextra", "mark mt c.1.0.n1.n2.s5,", field(5, lambda p: "100"))
mutate("markpast16", "mark mt a.1.48.", field(4, lambda p: p.replace(",20.-1.1,", ",20.1.1,")))
mutate("markboundary", "mark mt c.1610612736.0.n1,c.1610612736.",
       field(4, lambda p: p.replace("0.-1879048192", "0.-1610612736")))
mutate("markfailret", "markfail mt ", field(5, lambda p: "ret"))
mutate("markfailat", "markfail mt ", field(4, lambda p: "1"), lambda l: l.split(" ")[3] == "2")
mutate("markfailmissing", "markfail per a.1.48.", lambda l: l.replace(" 3 3 abort", " 1 1 abort"),
       lambda l: l.endswith(" 3 3 abort"))
# a caught failure: the exception not caught, another growth failed, a
# node's count past the failure written, the failing node's not
mutate("markcaughtret", "markcaught mt ", field(5, lambda p: "0"))
mutate("markcaughtat", "markcaught mt ", field(4, lambda p: "9"))
mutate("markcaughtpast", "markcaught mt a.1.48.", field(7, lambda p: p.replace(",2.1.1,", ",2.-1.1,", 1)))
mutate("markcaughtroot", "markcaught mt ", field(7, lambda p: p.replace("0.-1.1", "0.1.1", 1)))
# the push order among three children: the first child written in place
# of the second
mutate("markcaughtorder", "markcaught mt c.1.0.n1.n2.n3,",
       field(7, lambda p: p.replace(",1.1.1,2.-1.1,", ",1.-1.1,2.1.1,", 1)))
# a reset count written after the failing push instead of before
mutate("markcaughtreset", "markcaught mt c.1610612736.0.",
       field(7, lambda p: p.replace("0.-1879048192.1", "0.1610612736.1", 1)))
mutate("markfaildangle", "markfail mt a.1.48.", field(2, lambda p: p.replace(",c.-1.0,", ",c.-1.0.n999,", 1)))
mutate("markfailk", "markfail mt c.1.0.s3.", field(3, lambda p: "2"))
# drops on graphs lean_mark_mt shared: a survivor's multi-threaded count
# not decremented, a frozen child's count moved, the root's final
# multi-threaded drop leaving it unfreed, and a child's count changed by
# a drop the root survives
mutate("mtdropsurv", "del dec c.-1.0.n1.n2,c.-1.0,c.-2.0", field(4, lambda p: p.replace("2.-1", "2.-2")))
mutate("mtdropfrozen", "del dec c.-1.0.n1,c.-1879048192.0", field(4, lambda p: "1.-1879048191"))
mutate("mtdropfree", "del cold c.-1.0.n1.n2,c.-1.0.n3,a.-1.2.n3,s.-2.8", field(3, lambda p: p.replace("0.-,", "")))
mutate("mtdroproot", "del dec c.-2.0.n1,c.-1.0", field(4, lambda p: p.replace("1.-1", "1.-2")))
PY
# (the sticky-band mutations delete or rewrite the records the sticky
# coverage checks require, and cstrshort and decshort delete the long numerals':
# coverage is their check)
coverage_only="numstickysub numstickymod cstrshort decshort"
for m in survivor order size unfreed copybytes elemcount fobj sibling noercs ensurecap reuse \
    srcbyte srcelem mtelems truncate move numdigit numbool numrc numcap numesz numclaim \
    numalias numnoinc numoprc numcmprc numsticky numzerofree numzeronew numnoops numstickysub numstickymod \
    applyfree applyargs applyfix applyrc applycode applyfrc applyorder applyscalar \
    applyzero applyrefree gcdop landshare shiftdigit shiftrbig powhuge powfree gcdfree negdigit \
    cstrdigit decdigit deccap decrc succ thunkclo thunkorder thunkval thunkown thunktrc thunkagain \
    iowaittrc iowaitinc thunkinside iowaitmt iowaitkept succfree negfree shiftrfree powdomain \
    cstrsep thunkagainrc thunkshape thunkagainslots thunkcachedown thunkcachedword m5oprc noaliasgcd thunkreldrop \
    thunkinsidehdr thunkinsidefreed thunkstuckmt decunderscore \
    gcdwrongshare thunkmtinc gcdwrongvalue cstrshort gcdaliasvalue \
    decshort omuldigit divxfloor divxfree idivx powmod7 powmod0 log2 tzbig tzint sizebig hashsmall \
    nonneg btoint inttoint tointrc tonatdrop tonatfree tonatnew deckeep decnone decfield \
    apchainargs apchainres apchainfree apchainother apchaincap apchainfixcap apchainfixnew \
    markstop markfreeze markper marktask markbytes \
    markfree markbadfield markeven markreqdrop markreqsize markreqextra markpast16 markboundary \
    markfailret markfailk markfailat markfailmissing markfaildangle markcaughtret markcaughtat markcaughtpast markcaughtroot markcaughtorder markcaughtreset mtdropsurv mtdropfrozen mtdropfree mtdroproot; do
  if out=$(.lake/build/bin/contractcheck "$work/cmut-$m.txt" 2>&1 >/dev/null); then
    echo "contracts self-test: the $m mutation was not reported"; exit 1
  fi
  # a mutation must fail a record's own check, not only the coverage
  # check (which a result-word prefix could satisfy), unless it removes
  # the records coverage requires
  case " $coverage_only " in *" $m "*) continue ;; esac
  # (not grep -q: under pipefail its early exit can fail the pipeline
  # through grep -v's SIGPIPE on a long report)
  if ! grep -v -e '^contractcheck: no record starting ' -e '^contractcheck: only [0-9]* ' <<<"$out" |
      grep '^contractcheck: ' >/dev/null; then
    echo "contracts self-test: the $m mutation was reported only by coverage"; exit 1
  fi
done
# Milestones 3 to 5's mutations, each reported with its own diagnostic.
while IFS='|' read -r m want; do
  if out=$(.lake/build/bin/contractcheck "$work/cmut-$m.txt" 2>&1); then
    echo "contracts self-test: the $m mutation was not reported"; exit 1
  fi
  grep -qF "contractcheck: $want" <<<"$out" ||
    { echo "contracts self-test: the $m mutation was not reported as: $want"; exit 1; }
done <<'MUT'
mallocalign|malloc 18: not at an object address
mallocoverlap|malloc 7: the block overlaps a live one
mallocnull|malloc ffffffffffffffff: the frame changed
mallocfree|malloc 18: 1 frees
malloczero|malloc 0: usable size 0
mallocsmall|malloc 18: usable size 1
mifreesize|mifree s 18: frees 0.20, model 0.18
mifreetwice|mifree f 18: frees 0.-,1.-, model 0.-
mifreelife|mifree f 18: in use before, after, neighbours 1.1.1
mifreeframe|mifree f 64: a neighbour or the frame changed
heartbeat|heartbeat 1: 0 frees, frame 0
panicreturn|panic oom: returned
incobjrc|incobj 1: runtime 3, model 2
incobjbyte|incobj 1: the bytes after are not the object at count 2
incobjframe|incobj 1: the frame changed
rcafter|rcrun i0: node 0 is not ObjAt the model's object
rcorder|rcrun c0: frees
rcext|rcrun i0: the heap before is not RCSoundMT
rccycle|rcrun d0: frees
rcinuse|rcrun i0: blocks in use [0], model [0, 1]
rcframe|rcrun i0: the frame changed
rcdelta|rcrun i0: the heap's blocks changed ?:-, model the frees
delview|del: the heap's blocks changed -:0,?, model the frees
delframe|del: the frame changed
ctortag|ctor 244 3 1: outside AllocCtorPre
ctorbound|no constructor record at all three bounds
ctorfields|no constructor record at the most fields alone
mallocview|malloc 18: the heap's blocks changed r,?:-
panicsignal|panic allocobject: signal:11
rcbound|rcrun i0: node 1's bytes end at 38, its representation's at 35
delinuse|del: blocks in use [0, 1, 2], model [1, 2]
rcspare|rcrun i0: node 1's spare capacity changed
delbytes|del dec: node 2 is not ObjAt the model's object
tgetframe|tget t 1: the frame changed
rcsticky|rcrun i3: node 3 is not ObjAt the model's object
delacct|del dec: the heap before is not RCSoundMT
tgetres|tget t 1: returned s11
tgetfree|tget t 1: frees 1.-
tgetvalue|tget t 1: the value changed
taskimp|taskget s 1: the object is not ObjAt its bytes
MUT
# ASSUMED-BACKING-C: each backing check must be reported by its own
# diagnostic, on the record it is about.
python3 -I - "$work" <<'PY'
import sys
work = sys.argv[1]
lines = open(f"{work}/contracts.txt").read().split("\n")
def mutate(name, prefix, i, g):
    out, done = [], False
    for l in lines:
        if not done and l.startswith(prefix):
            ps = l.split(" "); m = g(ps[i], ps); assert m != ps[i], name
            ps[i] = m; l = " ".join(ps); done = True
        out.append(l)
    assert done, name
    open(f"{work}/cmut-{name}.txt", "w").write("\n".join(out))
# a description's fields (K.RC.E.SZ.CAP.BLK.U) k set by g
def d(g, *ks):
    return lambda p, ps=None: ".".join(g(x) if j in ks else x for j, x in enumerate(p.split(".")))
def item(n, g):
    return lambda p, ps=None: ",".join(g(x) if j == n else x for j, x in enumerate(p.split(",")))
def side(n, g):
    return lambda p: "/".join(g(x) if j == n else x for j, x in enumerate(p.split("/")))
def plus8(x):
    return format(int(x, 16) + 8, "x")
def const(v):
    return lambda p, ps=None: v
# a bk result's description, its freshness suffix (@+ or @-) kept
def res(g):
    def f(p, ps=None):
        dsc, rest = p.split("@", 1)
        return g(dsc) + "@" + rest
    return f
# the result off its block, a survivor's capacity changed with its
# backing kept, its block changed, its backing lost, a ref off a block,
# a wrong free size, an argument surviving a call that frees it, a sized
# free of another block, an argument not backed at entry, a new result
# where the call works in place, a reached object off its block, a
# borrowed operand's capacity changed, a result at count 0, a count the
# fixture does not run
mutate("bkblk", "bk spush.full t.1.", 4, res(d(plus8, 5)))
mutate("bkcap", "bk spush.room t.1.", 3, d(plus8, 4, 5, 6))
mutate("bkblock", "bk spush.room t.1.", 3, d(plus8, 5, 6))
mutate("bkbacking", "bk spush.room t.1.", 3, d(const("-"), 6))
mutate("bkheap", "bk rmk - ", 4, res(d(const("-"), 5)))
mutate("bkfreesz", "bk spush.full t.1.", 7, lambda p, ps: p.replace("0." + p.split(".")[1], "0." + plus8(p.split(".")[1]), 1))
mutate("bksurvive", "bk spush.full t.1.", 3, lambda p, ps: ps[2])
mutate("bkother", "bk spush.room t.1.", 7, const("?.18"))
mutate("bkseed", "bk spush.room t.1.", 2, d(const("-"), 5))
mutate("bkres", "bk spush.room t.1.", 4, lambda p, ps: ps[2] + "@+")
mutate("bkkid", "bk fdata s.1.", 5, item(0, d(const("-"), 5)))
mutate("bkop", "bk bslice.room s.1.", 6, item(0, side(1, d(plus8, 4, 5, 6))))
mutate("bkzero", "bk rmk - ", 4, res(d(const("0"), 1)))
mutate("bkcase", "bk spush.room t.1.", 2, d(const("3"), 1))
# the bkg records (fields: 2 SRC, 3 RES, 4 EXTRA, 5 FREES): a compacted
# object at a nonzero count, a deep-copy
# source's capacity changed, a copy off its block, a max sharing's array
# with its children swapped, a deep copy returning a source node, a
# compacted object outside the region, a copy at count 0, a source freed
mutate("bkgcompact", "bkg compact ", 3, item(0, d(const("1"), 1)))
mutate("bkgsrc", "bkg deepcopy ", 2, item(1, side(1, d(plus8, 4, 5, 6))))
mutate("bkgres", "bkg deepcopy ", 3, item(1, d(plus8, 5)))
mutate("bkgtopo", "bkg share ", 3, item(2, lambda x: x.replace(">1+3", ">3+1")))
mutate("bkgid", "bkg deepcopy ", 3, item(1, lambda x: x.replace("@+", "@n1")))
mutate("bkgregion", "bkg compact ", 3, item(0, lambda x: x.split("@")[0] + "@->" + x.split(">", 1)[1]))
mutate("bkgzero", "bkg deepcopy ", 3, item(0, d(const("0"), 1)))
mutate("bkgfree", "bkg deepcopy ", 5, const("0.-"))
# an in-place result at count 0, a missing operand, missing reached
# objects, a slice's exact growth doubled, a quick sharing's string
# copied, a held root at count 1, a returned state object off its block
mutate("bkcount", "bk spush.room t.1.", 3, d(const("0"), 1))
mutate("bkopmissing", "bk bslice.room s.1.", 6, const("-"))
mutate("bkkidmissing", "bk fdata s.1.", 5, const("-"))
mutate("bkarm", "bk bslice.exact s.1.", 4,
       res(lambda p: ".".join({4: "e", 5: "26", 6: "28"}.get(j, x) for j, x in enumerate(p.split(".")))))
mutate("bkgshareid", "bkg share ", 3, item(1, lambda x: x.replace("@n1", "@+")))
mutate("bkgroot", "bkg deepcopy.held ", 2, item(0, lambda x: x.replace("c.2.", "c.1.")))
def first_counted(p, ps=None):
    xs = p.split(",")
    k = next(j for j, x in enumerate(xs) if x.split(".")[1] != "0")
    xs[k] = d(const("-"), 5)(xs[k])
    return ",".join(xs)
mutate("bkgstate", "bkg sharestate ", 4, first_counted)
# a survivor's count not the call's, a result block that predates the
# call, a result's element size changed, a deep copy's scalar slot
# dropped, a copy that predates the call, a returned state that does not
# share a second call's result, a spawned task run inline
mutate("bkaftercount", "bk bslice.off s.2.", 3, d(const("1"), 1))
mutate("bkfresh", "bk spush.full t.1.", 4, lambda p, ps: p.replace("@+", "@-"))
mutate("bke", "bk fmk a.1.", 4, res(d(const("1"), 2)))
mutate("bkgslot", "bkg deepcopy ", 3, item(4, lambda x: x.replace(">sb", ">-")))
mutate("bkgfresh", "bkg deepcopy ", 3, item(0, lambda x: x.replace("@+", "@-")))
mutate("bkgstatesame", "bkgstate sharestate ", 2, const("0"))
mutate("bktask", "bktask ", 1, const("0"))
# a spawned task single-threaded, a float box of one word, a closure's
# capture not reached, a compacted string's capacity changed, a
# compacted root past its region, a borrowed root left one reference
# short, a returned state object at count 0, a size past the bound
mutate("bkspawnrc", "bk kspawn ", 4, res(d(const("1"), 1)))
mutate("bkfbox", "bk fdata s.1.", 5, item(0, d(const("8"), 3)))
mutate("bkcapture", "bk lapply l.1.", 5, const("-"))
mutate("bkgcap", "bkg compact ", 3, item(1, d(const("8"), 4)))
mutate("bkgroom", "bkg compact ", 3, item(0, lambda x: x.split("@")[0] + "@r1>" + x.split(">", 1)[1]))
mutate("bkgrootafter", "bkg deepcopy.held ", 2, item(0, side(1, d(const("1"), 1))))
mutate("bkgstate0", "bkg sharestate ", 4, item(0, d(const("0"), 1)))
mutate("bkbound", "bk spush.room t.1.", 2, d(const("200000"), 3, 4))
# the coverage: a case's record at one count missing, the spawned
# task's value record missing, a second-call record missing, a graph
# record replaced by the forked child's failure line
def lineset(name, prefix, new):
    out, done = [], False
    for l in lines:
        if not done and l.startswith(prefix):
            done = True
            if new is None: continue
            l = new
        out.append(l)
    assert done, name
    open(f"{work}/cmut-{name}.txt", "w").write("\n".join(out))
lineset("covbk", "bk spush.room t.-1.", None)
lineset("covtask", "bktask ", None)
lineset("covstate", "bkgstate sharestate.held ", None)
lineset("covchild", "bkg compact ", "bkg child status 1.0")
PY
while IFS='|' read -r m want; do
  if out=$(.lake/build/bin/contractcheck "$work/cmut-$m.txt" 2>&1); then
    echo "contracts self-test: the $m mutation was not reported"; exit 1
  fi
  grep -qF "contractcheck: $want" <<<"$out" ||
    { echo "contracts self-test: the $m mutation was not reported as: $want"; exit 1; }
done <<'MUT'
bkblk|bk spush.full: the result is not allocator-backed
bkcap|bk spush.room: the argument's capacity changed
bkblock|bk spush.room: the argument's block changed
bkbacking|bk spush.room: the argument's backing lost
bkheap|bk rmk: the result is not allocator-backed
bkfreesz|bk spush.full: the argument's frees
bksurvive|bk spush.full: the argument survives, expected freed
bkother|bk spush.room: a sized free of another block
bkseed|bk spush.room: the argument is not allocator-backed before the call
bkres|bk spush.room: the result t, expected =
bkkid|bk fdata: reached object 1 is not allocator-backed
bkop|bk bslice.room: operand 1's capacity changed
bkzero|bk rmk: the result at count 0, expected 1
bkcase|bk spush.room: no such case at count 3
bkgcompact|bkg compact: result object 0 at count 1
bkgsrc|bkg deepcopy: node 1's capacity changed
bkgres|bkg deepcopy: result object 1 is not allocator-backed
bkgtopo|bkg share: the result graph
bkgid|bkg deepcopy: result object 1 is n1
bkgregion|bkg compact: result object 0 is -, expected r
bkgzero|bkg deepcopy: result object 0 at count 0
bkgfree|bkg deepcopy: node 0 is freed
bkcount|bk spush.room: the argument's count after the call 0, expected 1
bkopmissing|bk bslice.room: operands [], expected [s]
bkkidmissing|bk fdata: reached objects [], expected [c.0.10, c.0.10]
bkarm|bk bslice.exact: the result's size and capacity 7 14, expected 7 7
bkgshareid|bkg share: result object 1 is +, expected n1
bkgroot|bkg deepcopy.held: the root at count 1, expected 2
bkgstate|bkg sharestate: returned state object 0 is not allocator-backed
bkaftercount|bk bslice.off: the argument's count after the call 1, expected 2
bkfresh|bk spush.full: the result's block was not allocated by the call
bke|bk fmk: the result's E 1, expected 8
bkgslot|bkg deepcopy: the result graph
bkgfresh|bkg deepcopy: result object 0 is -, expected +
bkgstatesame|bkgstate sharestate: the returned state does not give a second call the first call's root
bktask|bktask: on a worker 0
bkspawnrc|bk kspawn: the result at count 1, expected -1
bkfbox|bk fdata: reached objects [c.0.8, c.0.10], expected [c.0.10, c.0.10]
bkcapture|bk lapply: reached objects [], expected [t.3.4]
bkgcap|bkg compact: the result graph
bkgroom|bkg compact: result object 0's extent 40 past the region's 1 bytes
bkgrootafter|bkg deepcopy.held: the root's count after the call 1, expected 2
bkgstate0|bkg sharestate: returned state object 0 at count 0
bkbound|bad line bk spush.room
covbk|no bk spush.room record at count -1
covtask|no record starting bktask 
covstate|no record starting bkgstate sharestate.held 
covchild|unparsed line bkg child status 1.0
MUT
# A raw word in a surviving array argument equal to a node's checker
# address must be reported, not taken for that node.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_RAWSLOT -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-raw.o"
"$tc/bin/leanc" "$work/contracts-raw.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-raw"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-raw" > "$work/contracts-raw.txt"
cmp -s "$work/contracts.txt" "$work/contracts-raw.txt" && { echo "contracts self-test: the raw-slot mutation changed nothing"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-raw.txt" >/dev/null 2>&1; then
  echo "contracts self-test: the raw-slot mutation was not reported"; exit 1
fi
# A product that is its operand (lean_nat_big_mul(1, 2^64) returning the
# operand with one more reference, a sharing its contract does not allow)
# must be reported: the dumper recognizes the operand by its address.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_SHARE -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-sh.o"
"$tc/bin/leanc" "$work/contracts-sh.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-sh"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-sh" > "$work/contracts-sh.txt"
cmp -s "$work/contracts.txt" "$work/contracts-sh.txt" && { echo "contracts self-test: the sharing mutation changed nothing"; exit 1; }
if .lake/build/bin/contractcheck "$work/contracts-sh.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a product that is its operand was not reported"; exit 1
fi
# lean_nat_big_hash with a result bit flipped, and lean_decode_decimal_lit
# returning a small literal's value one more, must be reported.
for m in HASH DECODE; do
  "$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_$m -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-$m.o"
  "$tc/bin/leanc" "$work/contracts-$m.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-$m"
  env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-$m" > "$work/contracts-$m.txt"
  cmp -s "$work/contracts.txt" "$work/contracts-$m.txt" && { echo "contracts self-test: the $m mutation changed nothing"; exit 1; }
  if .lake/build/bin/contractcheck "$work/contracts-$m.txt" >/dev/null 2>&1; then
    echo "contracts self-test: the $m mutation was not reported"; exit 1
  fi
done
# lean_decode_decimal_lit changing a byte of a string that survives
# (count 2) must fail the run.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_OWNBYTE -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-ob.o"
"$tc/bin/leanc" "$work/contracts-ob.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-ob"
if env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-ob" > "$work/contracts-ob.txt" 2>/dev/null; then
  echo "contracts self-test: a changed owned operand was not reported"; exit 1
fi
# A big-number call that changes its borrowed operand's bytes
# (lean_nat_big_to_decimal flipping a digit byte) must fail the run.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_OPERAND -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-op.o"
"$tc/bin/leanc" "$work/contracts-op.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-op"
if env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-op" > "$work/contracts-op.txt" 2>/dev/null; then
  echo "contracts self-test: a changed operand was not reported"; exit 1
fi
# A marking that calls an operator new other than its worklist's new[]
# must fail the run, naming the call.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_MARKNEW -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-mn.o"
"$tc/bin/leanc" "$work/contracts-mn.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-mn"
if env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-mn" > "$work/contracts-mn.txt" 2> "$work/contracts-mn.err"; then
  echo "contracts self-test: an operator new during a marking was not reported"; exit 1
fi
grep -qF "contracts: _Znwm called during a marking" "$work/contracts-mn.err" ||
  { echo "contracts self-test: an operator new during a marking was not reported as such"; exit 1; }
# lean_io_wait changing its string value's bytes must be reported.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_TASKVALUE -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-tv.o"
"$tc/bin/leanc" "$work/contracts-tv.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-tv"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-tv" > "$work/contracts-tv.txt"
if .lake/build/bin/contractcheck "$work/contracts-tv.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a changed task value was not reported"; exit 1
fi
# Forcing that changes the thunk's m_other must be reported.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_THUNKHDR -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-th.o"
"$tc/bin/leanc" "$work/contracts-th.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-th"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-th" > "$work/contracts-th.txt"
if .lake/build/bin/contractcheck "$work/contracts-th.txt" >/dev/null 2>&1; then
  echo "contracts self-test: a changed thunk header was not reported"; exit 1
fi
# apfrees without its allocation-order guard must fail its synthetic test.
"$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_NOGUARD -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-ng.o"
"$tc/bin/leanc" "$work/contracts-ng.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-ng"
env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-ng" > "$work/contracts-ng.txt"
if .lake/build/bin/contractcheck "$work/contracts-ng.txt" >/dev/null 2>&1; then
  echo "contracts self-test: apfrees without its guard was not reported"; exit 1
fi
# Builds of the driver that break a contract: a heartbeat or a
# lean_inc that writes the frame, panic entry points that return, a get
# of a completed thunk or task that clears its value slot or writes the
# frame, a raw free logged but not made, the same for a cold drop's root
# in the RC runs and a deletion's root in the del records, a step that
# leaves a block allocated (inside the measured interval), the same for
# mi_malloc, mi_free, the heartbeat, lean_inc and the getters, a deletion
# that writes the frame, a drop that changes a survivor's tag, and a
# marking that writes an array's spare capacity. Each
# must be reported with its own diagnostics.
while IFS='|' read -r m wants; do
  "$cc" -std=gnu17 -fPIC -funwind-tables -fexceptions -O1 -DNDEBUG -DMUTATE_$m -Wall -Werror -I"$tc/include" -c fixtures/contracts.c -o "$work/contracts-$m.o"
  "$tc/bin/leanc" "$work/contracts-$m.o" "$work/markcatch.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size -Wl,--wrap=_Znam $newwraps -o "$work/contracts-$m"
  env -u LEAN_ABORT_ON_NONLINEAR "$work/contracts-$m" > "$work/contracts-$m.txt"
  if out=$(.lake/build/bin/contractcheck "$work/contracts-$m.txt" 2>&1); then
    echo "contracts self-test: the $m build was not reported"; exit 1
  fi
  IFS=';' read -ra ws <<<"$wants"
  for w in "${ws[@]}"; do
    grep -qF "contractcheck: $w" <<<"$out" ||
      { echo "contracts self-test: the $m build was not reported as: $w"; exit 1; }
  done
done <<'MUT'
HEARTBEAT|heartbeat 1: 0 frees, frame 0;heartbeat 1000: 0 frees, frame 0
INC|incobj 1: the frame changed
PANIC|panic oom: returned;panic overflow: returned;panic internal: returned
GET|tget s 1: the object changed;tget t 1: the object changed;taskget s 1: the object changed;taskget t 1: the object changed
NOFREE|mifree f 8: in use before, after, neighbours 1.1.1;mifree s 8: in use before, after, neighbours 1.1.1
RCTAG|rcrun d0: node 2 is not ObjAt the model's object
RCNOFREE|rcrun c1: blocks in use [1], model [];rcrun c0: blocks in use
DELNOFREE|del: blocks in use [0], model []
RCALLOC|rcrun i0: the heap's blocks changed
LEAK|malloc 1: the heap's blocks changed;mifree f 8: the heap's blocks changed;heartbeat 1: the heap's blocks changed;incobj 1: the heap's blocks changed;tget s 1: the heap's blocks changed;taskget s 1: the heap's blocks changed
DELFRAME|del: the frame changed
GETFRAME|tget s 1: the frame changed;taskget t 1: the frame changed
MARKSPARE|mark mt: node 0 changed beyond its count
MUT
# A change to m_rc alone must not matter: representations never read it.
"$check" "$work/mut-rc-only.txt" >/dev/null || { echo "fixtures self-test: an m_rc change was reported"; exit 1; }
echo "fixtures self-test: corruptions and contract mutations reported, m_rc ignored"
