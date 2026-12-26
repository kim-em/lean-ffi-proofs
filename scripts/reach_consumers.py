#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The declarations that read the reach sets, each use with its line.

Usage: python3 -I scripts/reach_consumers.py [ROOT [COMMIT]]

Evidence for PERSIST-REACH (STATUS.md; docs/TRUST.md's `GState` row), not a
check `scripts/check.sh` runs. It reads `LeanObjectModel/*.lean` of the git
repository ROOT (default `.`) at COMMIT (default 61e71096, the commit the
classification was made at), with `git show COMMIT:PATH`, never the working
tree. Comments are blanked first. For every declaration other than a theorem
or lemma (a `def`, `abbrev`, `structure`, `inductive`, `class` or
`instance`) that names `Accessible`, `OtherAccessible`, `AccessibleX`,
`AccessibleS`, `CallAccessible` or `CallAccessibleR` (the sets whose root
counts a live object at count 0), it prints the declaration, then each line
naming one. Whether a use is a permission of the call's own steps, of the
other threads' or a negated obligation is read off each line by hand (the
classification in STATUS.md). The declarations are found by a pattern: a
declaration opened by a form it does not match is missed, and so is one
that states a count-0 root of its own without naming these sets (at
61e71096, `CallStableReach`, `RunState.CallLoan` with `Lender.OK`, the lift
premises' global roots, `OtherStableReach` and `GState.UnparkedReach`,
found by reading and listed in STATUS.md).
"""
import re
import subprocess
import sys

NAMES = ['CallAccessibleR', 'CallAccessible', 'OtherAccessible', 'AccessibleX', 'AccessibleS', 'Accessible']
USE = re.compile(r'(?<![\w.])(?:[\w]*\.)?(' + '|'.join(NAMES) + r')(?![\w])')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*'
                  r'(def|abbrev|structure|inductive|class|theorem|lemma|instance|opaque|axiom)\s+([^\s:({\[]+)', re.M)


def blank(m):
    return re.sub(r'[^\n]', ' ', m.group(0))


def main(argv):
    root = argv[1] if len(argv) > 1 else '.'
    commit = argv[2] if len(argv) > 2 else '61e71096'
    git = ['git', '-C', root]
    paths = subprocess.run(git + ['ls-tree', '-r', '--name-only', commit, '--', 'LeanObjectModel'],
                           capture_output=True, check=True, text=True).stdout.split()
    count = 0
    for p in sorted(x for x in paths if x.endswith('.lean')):
        t = subprocess.run(git + ['show', f'{commit}:{p}'], capture_output=True, check=True, text=True).stdout
        t = re.sub(r'/-.*?-/', blank, t, flags=re.S)
        t = re.sub(r'--[^\n]*', blank, t)
        lines = t.split('\n')
        ms = list(DECL.finditer(t))
        for i, m in enumerate(ms):
            if m.group(1) in ('theorem', 'lemma') or m.group(2) in NAMES:
                continue
            end = ms[i + 1].start() if i + 1 < len(ms) else len(t)
            first = t.count('\n', 0, m.start())
            last = t.count('\n', 0, end)
            uses = [(k + 1, lines[k].strip()) for k in range(first, last) if USE.search(lines[k])]
            if uses:
                count += 1
                print(f'{p}:{first + 1} {m.group(1)} {m.group(2)}')
                for k, line in uses:
                    print(f'  {k}: {line[:160]}')
    print(f'reach_consumers: at {commit}, {count} declarations')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
