# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Instrument the C that `lean -c` emits for fixtures/Closures.lean
(scripts/closures.sh, decision 26 b′ stage 3).

Usage: python3 -I scripts/closures.py IN.c OUT.c

Includes fixtures/closures_shim.h right after lean.h, so that the
emitted code's count and allocation calls are traced, and wraps the
code of every closure the file builds (the function a
`lean_alloc_closure` call or a static closure's `m_fun` names) in
`lom_enter` and `lom_exit` (fixtures/closures.c): the definition is
renamed NAME___lom_impl and NAME becomes a function of the same
parameters that logs the call. Prints the names wrapped, one per line.

Fails closed on what the trace would not see: every function the codes
call, directly or through functions this file defines, must be one the
shim traces or one of `PURE`, which read their arguments and write
nothing on the heap (`lean_ctor_get`, `lean_box`, ...); a call of any
other function (a runtime helper, an extern, compiled code of another
module) is an error. Exits 1 when a code has no definition or a
parameter that is not an object, or calls a function outside these.
"""
import re
import sys

src = open(sys.argv[1]).read()
inc = "#include <lean/lean.h>\n"
if src.count(inc) != 1:
    print("closures.py: no single include of lean.h"); sys.exit(1)
src = src.replace(inc, inc + '#include "closures_shim.h"\n')
names = sorted(set(re.findall(r"lean_alloc_closure\(\(void\*\)\((\w+)\)", src)) |
               set(re.findall(r"\.m_fun = \(void\*\)(\w+),", src)))
# The shim's traced helpers, and those without heap effects.
TRACED = {"lean_inc_ref_n", "lean_inc_ref", "lean_inc_n", "lean_inc", "lean_dec_ref", "lean_dec",
          "lean_alloc_ctor", "lean_alloc_closure", "lean_panic_fn", "lean_panic_fn_borrowed",
          "lean_ctor_set", "lean_closure_set"}
PURE = {"lean_ctor_get", "lean_closure_get", "lean_box", "lean_unbox", "lean_is_scalar",
        "lean_unsigned_to_nat", "lean_nat_dec_eq", "lean_string_utf8_byte_size"}
bodies, cur, depth = {}, None, 0
for l in src.split("\n"):
    if cur is None:
        m = re.match(r"(?:LEAN_EXPORT |static )?[\w\* ]*?\b(\w+)\([^;]*\)\{$", l)
        if m: cur, depth = m.group(1), 0; bodies[cur] = []
    if cur is not None:
        bodies[cur].append(l)
        depth += l.count("{") - l.count("}")
        if depth == 0: cur = None
if cur is not None: print(f"closures.py: the body of {cur} does not end"); sys.exit(1)
# Every `(` in a body, after comments and string and character literals
# are removed and the emitter's casts (`(lean_object*)(x)`) blanked, is
# classified by what precedes it: an identifier is a call (or a keyword),
# a `)` or `]` an indirect call, which is rejected, and anything else
# (an operator, `(`, `,`, the start) a parenthesized expression.
LEXEME = re.compile(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'', re.S)
CAST = re.compile(r"\((?:const )?(?:lean_object|void|uint8_t|uint16_t|uint32_t|uint64_t|size_t|double|float)\s*\**\s*\)")
KEYWORDS = {"if", "while", "for", "switch", "return", "sizeof"}
seen, todo, bad = set(), list(names), set()
while todo:
    f = todo.pop()
    if f in seen or f not in bodies: continue
    seen.add(f)
    text = CAST.sub(" ", LEXEME.sub(" ", "\n".join(bodies[f][1:])))
    for m in re.finditer(r"\(", text):
        before = text[:m.start()].rstrip()
        g = re.search(r"([A-Za-z_]\w*)$", before)
        if g:
            g = g.group(1)
            if g in bodies: todo.append(g)
            elif g not in TRACED | PURE | KEYWORDS: bad.add(g)
        elif before.endswith((")", "]")):
            bad.add(f"an indirect call in {f}")
missing = [n for n in names if n not in bodies]
if missing: print(f"closures.py: no definition of {missing}"); sys.exit(1)
if bad:
    print(f"closures.py: the codes call {sorted(bad)}, which the trace does not account for"); sys.exit(1)
lines = src.split("\n")
for name in names:
    defs = [i for i, l in enumerate(lines)
            if re.match(rf"(?:LEAN_EXPORT |static )?lean_object\* {name}\((.*)\)\{{$", l)]
    if len(defs) != 1:
        print(f"closures.py: {len(defs)} definitions of {name}"); sys.exit(1)
    i = defs[0]
    params = re.match(rf".*?{name}\((.*)\)\{{$", lines[i]).group(1).split(", ")
    if not all(re.fullmatch(r"lean_object\* \w+", p) for p in params):
        print(f"closures.py: {name} has a parameter that is not an object: {params}"); sys.exit(1)
    lines[i] = lines[i].replace(f" {name}(", f" {name}___lom_impl(", 1)
    depth, j = lines[i].count("{") - lines[i].count("}"), i + 1
    while depth > 0:
        depth += lines[j].count("{") - lines[j].count("}"); j += 1
    ps = [p.split()[1] for p in params]
    wrapper = [f"LEAN_EXPORT lean_object* {name}({', '.join(params)}){{",
               f"lean_object* lom_args[] = {{{', '.join(ps)}}};",
               f'lom_enter("{name}", {len(ps)}, lom_args);',
               f"lean_object* lom_r = {name}___lom_impl({', '.join(ps)});",
               "lom_exit(lom_r);",
               "return lom_r;",
               "}"]
    lines[j:j] = wrapper
decls = ["void lom_enter(const char *fn, int n, lean_object **args);", "void lom_exit(lean_object *r);"]
out = "\n".join(lines).replace('#include "closures_shim.h"\n', '#include "closures_shim.h"\n' + "\n".join(decls) + "\n", 1)
open(sys.argv[2], "w").write(out)
for n in names:
    print(n)
