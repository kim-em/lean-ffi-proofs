#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The runtime source audit of the decimal split path's trusted grammar.

Usage: python3 -I scripts/runtime_audit.py [ROOT]
       python3 -I scripts/runtime_audit.py --self-test [ROOT]

LeanObjectModel/DecGrammar.lean is a trusted reading of the runtime's
decimal printing (docs/TRUST.md). Its docstrings cite the runtime source
by `file:line` or `file:first-last`. scripts/runtime_audit.pins pins each
cited range: its site name, origin, path in the Lean repository, lines,
and the SHA-256 of those lines at the pinned commit. This check fails
closed:

- `LOM_LEAN4_SRC` must name a git checkout of leanprover/lean4 holding the
  pinned commit; the ranges are read with `git show COMMIT:PATH`, never
  from the working tree. Unset, or a missing commit or blob, fails.
  `LOM_AUDIT_OPTOUT=1` skips the check and prints that it did (an
  opted-out run is not evidence for a change touching the pins or the
  grammar);
- the `toolchain` line must equal lean-toolchain, and the `review` line
  must name that toolchain and the pinned commit: a row or commit moved
  without a recorded review of both the bootstrap C and the release IR
  fails;
- every site in `SITES` (this script's inventory, kept by hand from the
  grammar's definitions) has exactly one row, and every row is a site;
- every row's range is within its file and its digest matches;
- an origin `toolchain-lean` row's lines equal the installed toolchain's
  copy (`lean --print-prefix`): its Lean sources and `lean.h`;
- every runtime citation in the grammar lies inside a pinned range of a
  file of that name, and every pinned range is cited exactly at least
  once.

Prints a summary line and exits 0, or the problems and exits 1.
`--self-test` runs the check on mutated copies of the pins and the
grammar and requires each to fail for its reason.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

GRAMMAR = 'LeanObjectModel/DecGrammar.lean'
PINS = 'scripts/runtime_audit.pins'
ORIGINS = ('toolchain-lean', 'upstream-git')
# Each cited file name, bound to the one path and origin a citation of it means:
# a row's path must be its name's, so a citation `Div.c:N` checks only that file.
CANON = {
    'BigRuntime.lean': ('toolchain-lean', 'src/Init/Data/Nat/BigRuntime.lean'),
    'Basic.lean': ('toolchain-lean', 'src/Init/Data/Nat/Big/Basic.lean'),
    'Div.lean': ('toolchain-lean', 'src/Init/Data/Nat/Big/Div.lean'),
    'lean.h': ('toolchain-lean', 'src/include/lean/lean.h'),
    'object.cpp': ('upstream-git', 'src/runtime/object.cpp'),
    'BigRuntime.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/BigRuntime.c'),
    'Basic.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/Big/Basic.c'),
    'Div.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/Big/Div.c'),
    'Repr.c': ('upstream-git', 'stage0/stdlib/Init/Data/Repr.c'),
}

# The inventory: each site, and the trusted definitions whose reading it
# supports. Kept independently of the pins: a row the pins drop, or add,
# fails here.
SITES = {
    'dec.export': 'DecTraceOn (the borrowed export)',
    'dec.exportRetain': 'decSkel, DecRetSite.export',
    'dec.maxBytes': 'decMaxBytes',
    'dec.limbs': 'decLimbs',
    'dec.chunksLoop': 'decChunks, decRecSkel.decLeaf',
    'dec.divModDispatch': 'decRecSkel (both divMod arms one drop)',
    'dec.printing': 'decGuard, decRecSkel, decSkel',
    'dec.splitDigits': 'decSplitDigits, DecEntry',
    'dec.pows': 'decPows',
    'dec.dropDividendKnuth': 'DecDropSite.dividend',
    'dec.dropDividendNewtonDown': 'DecDropSite.dividend',
    'dec.dropDividendNewtonUp': 'DecDropSite.dividend',
    'dec.zeroPair': 'DecPairSite.basecaseLt, DecActOp.zeroAlloc (the short divisor or dividend)',
    'dec.zeroPairLt': 'DecPairSite.basecaseLt, DecActOp.zeroAlloc (a < b)',
    'dec.zeroNode': 'DecRetSite.remProj, decRecSkel (zero quotient)',
    'dec.rootAcc': 'DecEv.allocAcc, DecActOp.accAlloc',
    'dec.leafDrop': 'DecDropSite.leaf',
    'dec.leafPair': 'DecPairSite.chunksLoop',
    'dec.renderOnce': 'the warm-render scope (Nat.reprFast once cells)',
    'dec.childDec': 'DecDropSite.pairSlot1',
    'dec.delCore': 'DecDropSite.pairSlot1, DecActOp.retirePair',
    'dec.zeroAlloc': 'DecActOp.zeroAlloc',
    'dec.mkArray': 'decFillW, DecEvExp.fill',
    'dec.onceCold': 'the warm-render scope (the cold path)',
    'dec.incRefN': 'DecActOp.incImm, incSkip, incCheck',
    'dec.decRef': 'DecActOp.decWhole, relCheck',
    'dec.allocArray': 'DecActOp.fillAlloc',
    'dec.privFill': 'DecPrivForm (the one array adopted size first: the fill, fillAlloc)',
    'dec.privEmptyPows': 'DecPrivForm (an empty array with capacity, encoded at adoption)',
    'dec.privEmptyAcc': 'DecPrivForm, DecActOp.accAlloc (the root accumulator, empty, encoded)',
    'dec.privEmptySmall': 'DecPrivForm (an empty array with capacity, encoded at adoption)',
    'dec.privEmptyDigits': 'DecPrivForm (outside the decimal path: ofDigitsDC, parsing)',
    'dec.privReprArrayInit': 'DecPrivForm (outside the warm path: a closed-term initializer)',
    'dec.privPushGrow': 'DecPrivForm (an exclusive full array grown by lean_array_push)',
}

CITE = re.compile(r'([A-Za-z0-9_]+\.(?:lean|c|cpp|h)):(\d+)(?:-(\d+))?')


def git_lines(src, commit, path):
    r = subprocess.run(['git', '-C', src, 'show', f'{commit}:{path}'], capture_output=True)
    if r.returncode != 0:
        return None
    return r.stdout.split(b'\n')


def toolchain_copy(path):
    try:
        prefix = subprocess.run(['lean', '--print-prefix'], capture_output=True, check=True,
                                text=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    if path.startswith('src/Init/'):
        f = os.path.join(prefix, 'src', 'lean', path[len('src/'):])
    elif path == 'src/include/lean/lean.h':
        f = os.path.join(prefix, 'include', 'lean', 'lean.h')
    else:
        return None
    try:
        with open(f, 'rb') as h:
            return h.read().split(b'\n')
    except OSError:
        return None


def check(root, src, toolchain_lines=toolchain_copy):
    probs = []
    try:
        pins = open(os.path.join(root, PINS)).read().split('\n')
        grammar = open(os.path.join(root, GRAMMAR)).read()
        tc = open(os.path.join(root, 'lean-toolchain')).read().strip()
    except OSError as e:
        return [f'cannot read: {e}'], 0
    head, rows = {}, []
    for n, line in enumerate(pins, 1):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split()
        if f[0] in ('toolchain', 'commit', 'review'):
            if f[0] in head:
                probs.append(f'line {n}: a second `{f[0]}` line')
            head[f[0]] = f[1:]
        elif len(f) == 6:
            rows.append((n, f))
        else:
            probs.append(f'line {n}: not a row: {line}')
    for k in ('toolchain', 'commit', 'review'):
        if k not in head:
            probs.append(f'no `{k}` line')
    if probs:
        return probs, 0
    if head['toolchain'] != [tc]:
        probs.append(f'the pinned toolchain {head["toolchain"]} is not lean-toolchain {tc}')
    commit = head['commit'][0] if len(head['commit']) == 1 else ''
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        probs.append(f'the commit {head["commit"]} is not a full SHA')
    if len(head['review']) < 2 or head['review'][0] != tc or head['review'][1] != commit:
        probs.append('the `review` line does not name the pinned toolchain and commit: '
                     'the pins moved without a recorded review')
    if subprocess.run(['git', '-C', src, 'cat-file', '-e', f'{commit}^{{commit}}'],
                      capture_output=True).returncode != 0:
        return probs + [f'LOM_LEAN4_SRC={src} has no commit {commit}'], 0
    seen = {}
    ranges = []
    for n, (site, origin, path, a, b, digest) in rows:
        if site in seen:
            probs.append(f'line {n}: the site {site} again (line {seen[site]})')
            continue
        seen[site] = n
        if site not in SITES:
            probs.append(f'line {n}: {site} is no site of the inventory')
        if origin not in ORIGINS:
            probs.append(f'line {n}: unknown origin {origin}')
        canon = CANON.get(os.path.basename(path))
        if canon is None:
            probs.append(f'line {n}: {path} is no canonical file of the inventory')
        elif canon != (origin, path):
            probs.append(f'line {n}: {origin} {path} is not the canonical {canon[0]} {canon[1]}')
        if not (a.isdigit() and b.isdigit()) or not (1 <= int(a) <= int(b)):
            probs.append(f'line {n}: bad range {a}-{b}')
            continue
        a, b = int(a), int(b)
        lines = git_lines(src, commit, path)
        if lines is None:
            probs.append(f'line {n}: no blob {commit}:{path}')
            continue
        if b > len(lines):
            probs.append(f'line {n}: {path} has {len(lines)} lines, not {b}')
            continue
        text = b'\n'.join(lines[a - 1:b])
        if hashlib.sha256(text).hexdigest() != digest:
            probs.append(f'line {n}: {site}: the digest of {path}:{a}-{b} changed')
        if origin == 'toolchain-lean':
            t = toolchain_lines(path)
            if t is None:
                probs.append(f'line {n}: no toolchain copy of {path}')
            elif b'\n'.join(t[a - 1:b]) != text:
                probs.append(f'line {n}: the toolchain copy of {path}:{a}-{b} differs from {commit}')
        ranges.append((site, os.path.basename(path), a, b))
    for site in SITES:
        if site not in seen:
            probs.append(f'the site {site} ({SITES[site]}) has no row')
    exact = set()
    for m in CITE.finditer(grammar):
        name, a = m.group(1), int(m.group(2))
        b = int(m.group(3)) if m.group(3) else a
        hit = [r for r in ranges if r[1] == name and r[2] <= a and b <= r[3]]
        if name not in CANON:
            probs.append(f'the grammar cites {m.group(0)}, a file of no canonical path')
        elif not hit:
            probs.append(f'the grammar cites {m.group(0)}, inside no pinned range')
        for r in ranges:
            if r[1] == name and r[2] == a and r[3] == b:
                exact.add(r[0])
    for r in ranges:
        if r[0] not in exact:
            probs.append(f'the pinned range {r[0]} ({r[1]}:{r[2]}-{r[3]}) is cited nowhere in the grammar')
    return probs, len(rows)


def run(root):
    if os.environ.get('LOM_AUDIT_OPTOUT') == '1':
        print('runtime audit: OPTED OUT (LOM_AUDIT_OPTOUT=1): not evidence for a change '
              'to the runtime pins or the decimal grammar')
        return 0
    src = os.environ.get('LOM_LEAN4_SRC')
    if not src:
        print('runtime audit: LOM_LEAN4_SRC is not set (a leanprover/lean4 checkout holding '
              'the pinned commit; see README.md)')
        return 1
    probs, n = check(root, src)
    if probs:
        print('runtime audit: FAILED'); print('\n'.join(probs)); return 1
    print(f'runtime audit: {n} runtime ranges match the pinned commit and are each cited by '
          'the decimal grammar: OK')
    return 0


def self_test(root):
    src = os.environ.get('LOM_LEAN4_SRC')
    if not src:
        print('runtime audit self-test: LOM_LEAN4_SRC is not set'); return 1
    base, _ = check(root, src)
    if base:
        print('runtime audit self-test: the tree itself fails:'); print('\n'.join(base)); return 1
    pins0 = open(os.path.join(root, PINS)).read()
    gram0 = open(os.path.join(root, GRAMMAR)).read()
    rows = [l for l in pins0.split('\n') if l.startswith('dec.')]
    r0 = rows[0].split()

    def edit_row(i, j, v):
        f = rows[i].split(); f[j] = v
        return pins0.replace(rows[i], ' '.join(f))

    toolchain_row = next(l for l in rows if l.split()[1] == 'toolchain-lean')
    mutations = [
        ('a changed digest', edit_row(0, 5, '0' * 64), gram0, 'changed'),
        ('a dropped row', pins0.replace(rows[0] + '\n', ''), gram0, 'has no row'),
        ('a duplicated row', pins0.replace(rows[0], rows[0] + '\n' + rows[0]), gram0, 'again'),
        ('an unknown site', pins0.replace(r0[0] + ' ', 'dec.unknown ', 1), gram0, 'no site of the inventory'),
        ('a range past the file', edit_row(0, 4, '999999'), gram0, 'lines, not'),
        ('a reversed range', edit_row(0, 3, '9999'), gram0, 'bad range'),
        ('a missing blob', edit_row(0, 2, 'src/no/such/file.lean'), gram0, 'no blob'),
        ('a row at another file of the same name', edit_row(0, 2, 'tests/Init/Data/Nat/BigRuntime.lean'),
         gram0, 'is not the canonical'),
        ('a row at its file under the other origin', edit_row(0, 1, 'upstream-git'), gram0, 'is not the canonical'),
        ('a citation of a file of no canonical path', pins0, gram0 + '\n-- Other.c:1-2\n', 'no canonical path'),
        ('an unknown origin', edit_row(0, 1, 'elsewhere'), gram0, 'unknown origin'),
        ('a moved commit without review',
         re.sub(r'(?m)^review .*$', 'review leanprover/lean4:v4.38.0-rc1 ' + '1' * 40 + ' x', pins0),
         gram0, 'without a recorded review'),
        ('a short commit', re.sub(r'(?m)^commit (\w+)$', 'commit 4b0b4e96', pins0), gram0, 'not a full SHA'),
        ('another toolchain', re.sub(r'(?m)^toolchain .*$', 'toolchain leanprover/lean4:v0', pins0), gram0,
         'is not lean-toolchain'),
        ('an uncited citation', pins0, gram0 + '\n-- Div.c:1-2\n', 'inside no pinned range'),
        ('a pinned range cited nowhere', pins0,
         gram0.replace('Div.c:3474-3478', 'Div.c:3475-3478'), 'cited nowhere'),
    ]
    failed = 0
    for desc, pins, gram, want in mutations:
        d = tempfile.mkdtemp(prefix='runtime-audit-', dir=os.environ.get('TMPDIR', '/var/tmp'))
        try:
            os.makedirs(os.path.join(d, 'scripts')); os.makedirs(os.path.join(d, 'LeanObjectModel'))
            shutil.copy(os.path.join(root, 'lean-toolchain'), d)
            open(os.path.join(d, PINS), 'w').write(pins)
            open(os.path.join(d, GRAMMAR), 'w').write(gram)
            probs, _ = check(d, src)
        finally:
            shutil.rmtree(d)
        if any(want in p for p in probs):
            print(f'self-test: rejected: {desc}')
        else:
            print(f'self-test: NOT REJECTED for its reason: {desc}: {probs[:2]}'); failed += 1
    # a toolchain copy that differs from the commit
    probs, _ = check(root, src, toolchain_lines=lambda p: [b'differs'] * 100000)
    if any('toolchain copy' in p for p in probs):
        print('self-test: rejected: a toolchain copy differing from the commit')
    else:
        print('self-test: NOT REJECTED: a toolchain copy differing from the commit'); failed += 1
    probs, _ = check(root, '/nonexistent-lean4')
    if any('has no commit' in p for p in probs):
        print('self-test: rejected: a checkout without the commit')
    else:
        print('self-test: NOT REJECTED: a checkout without the commit'); failed += 1
    if failed:
        return 1
    print(f'self-test: the runtime audit rejects each of {len(mutations) + 2} mutations, each for its reason')
    return 0


def main(argv):
    args = argv[1:]
    if args and args[0] == '--self-test':
        return self_test(args[1] if len(args) > 1 else '.')
    return run(args[0] if args else '.')


if __name__ == '__main__':
    sys.exit(main(sys.argv))
