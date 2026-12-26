#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Which `lean_obj_once` cells each exported function of the compiled library can reach.

Usage: LOM_LEAN4_SRC=<lean4 checkout> python3 -I scripts/once_reach.py [ROOT]

Evidence for the decimal row's once-cell premise (docs/TRUST.md, STATUS.md
DEC-RENDER-COLD), not a check `scripts/check.sh` runs. It reads, at the commit
pinned in ROOT/scripts/runtime_audit.pins (with `git show COMMIT:PATH`, never
the working tree), the bootstrap C of the core library (`stage0/stdlib/Init`,
every `.c` file) and the runtime (`src/runtime`, `src/include/lean/lean.h`).
It builds a call graph over-approximately: a function's edges are every
defined function its body names (a call, or a pointer to it, as a closure's
code or a once cell's initializer), and a once cell's initializer is reached
from every function that reads the cell. Runtime functions are graph nodes
too (every function the runtime defines, under any name; a C++ name
defined twice, or a method, is one node over all its bodies), their bodies
found by matching braces from each definition and their edges every
defined name they mention, so a call into the runtime that calls back into
compiled code (`lean_nat_big_lt`'s `lean_bignum_nat_big_lt`) is followed. For each exported `lean_*` function of
`stage0/stdlib/Init` it prints the once cells (`lean_obj_once` and the
scalar `lean_*_once` helpers, lean.h) reachable from it, if any, then the
counts. A module global named in a body is an edge to its value, and a
value's edges are the functions and other values its initializer (`_init_`
and its name) names: its code, if a closure, is what a call can run through
it, while the initializer's own run, at module initialization or at the
once cell's first read (an edge of the reader's), is not the caller's.
A closure's code is followed where the closure is built, since building
one names its code (`lean_alloc_closure`), not where it is applied: a
closure an export receives from its caller (`lean_string_foldl`'s `f`) is
not followed, nor is a call through another pointer the runtime computes
(an external object's class functions). The graph is a heuristic: its
bodies are found by pattern, so it may add edges (a named function's
pointer counts as a call) and miss a call it cannot resolve. The cells it
prints are candidates, to be confirmed in the pinned C (for
`lean_nat_big_to_decimal`, `Nat.reprFast`'s two reads at
`renderDecimal`'s calls), and a cell it does not print is evidence, not
proof, that none is reached.
"""
import os
import re
import subprocess
import sys

STAGE0 = 'stage0/stdlib/Init'
RUNTIME = ('src/runtime', 'src/include/lean/lean.h')
C_HDR = re.compile(r'^(?:LEAN_EXPORT |static |LEAN_EXPORT static )?(?:inline )?'
                   r'[A-Za-z_][\w ]*\**\s*\b((?:l_|lean_|_init_)\w*)\(([^;{]*)\)\s*\{\s*$', re.M)
RT_HDR = re.compile(r'^[^\n;#/=]*?\b([A-Za-z_]\w*)\s*\(([^;{}()]|\([^()]*\))*\)\s*(?:const\s*)?(?:noexcept\s*)?\{', re.M)
RT_SKIP = {'if', 'for', 'while', 'switch', 'return', 'sizeof', 'catch', 'defined'}
WORD = re.compile(r'\b([A-Za-z_]\w*)')
IDENT = re.compile(r'\b((?:l_|_init_l_|lean_)\w+)')
ONCE = re.compile(r'lean_(?:obj|uint8|uint16|uint32|uint64|usize|float32|float)_once\(\s*&(\w+)\s*,\s*&\w+\s*,\s*(\w+)\s*\)')


def git(src, *args):
    return subprocess.run(['git', '-C', src, *args], capture_output=True, check=True).stdout


def files(src, commit, paths, exts):
    out = git(src, 'ls-tree', '-r', '--name-only', commit, '--', *paths).decode().split('\n')
    return [p for p in out if p.endswith(exts)]


def blob(src, commit, path):
    return git(src, 'show', f'{commit}:{path}').decode('utf-8', 'replace')


def brace_body(t, i):
    depth = 0
    for j in range(i, len(t)):
        if t[j] == '{':
            depth += 1
        elif t[j] == '}':
            depth -= 1
            if depth == 0:
                return t[i:j + 1]
    return t[i:]


def main(argv):
    root = argv[1] if len(argv) > 1 else '.'
    src = os.environ.get('LOM_LEAN4_SRC')
    if not src:
        print('once_reach: LOM_LEAN4_SRC is not set (a leanprover/lean4 checkout holding the pinned commit)')
        return 1
    pins = open(os.path.join(root, 'scripts/runtime_audit.pins')).read()
    commit = re.search(r'^commit ([0-9a-f]{40})$', pins, re.M).group(1)
    bodies, exports, runtime = {}, set(), set()
    for p in files(src, commit, [STAGE0], ('.c',)):
        t = blob(src, commit, p)
        ms = list(C_HDR.finditer(t))
        for i, m in enumerate(ms):
            end = ms[i + 1].start() if i + 1 < len(ms) else len(t)
            bodies.setdefault(m.group(1), []).append(t[m.end():end])
            if m.group(0).startswith('LEAN_EXPORT') and m.group(1).startswith('lean_'):
                exports.add(m.group(1))
    for p in files(src, commit, list(RUNTIME), ('.cpp', '.h', '.c')):
        t = blob(src, commit, p)
        for m in RT_HDR.finditer(t):
            if m.group(1) not in RT_SKIP:
                bodies.setdefault(m.group(1), []).append(brace_body(t, m.end() - 1))
                runtime.add(m.group(1))
    edges, cells = {}, {}
    for n, bs in bodies.items():
        e, c = set(), set()
        for b in bs:
            names = WORD.findall(b) if n in runtime else IDENT.findall(b)
            e.update(x for x in names if x in bodies and x != n)
            e.update('val:' + x for x in names if '_init_' + x in bodies)
            for m in ONCE.finditer(b):
                c.add(m.group(1))
                e.add(m.group(2))
        edges[n], cells[n] = e, c
    # A module global's value (`val:` and its name), built by its initializer: what a call
    # can run through it is the code that value names, not the initializer's own run, done
    # at module initialization (or at the once cell's first read, an edge above).
    for n in [x for x in bodies if x.startswith('_init_')]:
        e = set()
        for b in bodies[n]:
            for x in IDENT.findall(b):
                if x in bodies and not x.startswith('_init_'):
                    e.add(x)
                if '_init_' + x in bodies:
                    e.add('val:' + x)
        edges['val:' + n[len('_init_'):]] = e
    print(f'once_reach: at {commit}')
    reaching = 0
    for x in sorted(exports):
        seen, todo = set(), [x]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(edges.get(n, ()))
        found = sorted(set().union(*(cells.get(n, set()) for n in seen)))
        if found:
            reaching += 1
            print(f'{x}: {", ".join(found)}')
    print(f'once_reach: {len(exports)} exports read, {reaching} reaching a once cell')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
