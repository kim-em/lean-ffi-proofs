# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Instrument the C that `lean -c` emits for fixtures/Closures.lean
(scripts/closures.sh, the operation rules' third stage).

Usage: python3 -I scripts/closures.py IN.c OUT.c

Includes fixtures/closures_shim.h right after lean.h, so that the
emitted code's count and allocation calls are traced, and wraps the
code of every closure the file builds (the function a
`lean_alloc_closure` call or a static closure's `m_fun` names) in
`lom_enter` and `lom_exit` (fixtures/closures.c): the definition is
renamed NAME___lom_impl and NAME becomes a function of the same
parameters that logs the call. Prints the names wrapped, one per line.

What the codes call is not checked here but on the compiled object
(scripts/closures.sh, claim C1). Exits 1 when a code has no single
definition or has a parameter that is not an object.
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
