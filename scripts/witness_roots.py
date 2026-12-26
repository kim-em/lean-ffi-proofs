#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The merged witnesses whose call steps may use a count-0 root.

Usage: python3 -I scripts/witness_roots.py [ROOT [COMMIT]]

Evidence for PERSIST-REACH (STATUS.md), not a check `scripts/check.sh` runs.
It reads `LeanObjectModel/*.lean` and `tests/**/*.lean` of the git repository
ROOT (default `.`) at COMMIT (default 61e71096, the commit the result in
STATUS.md was read at), with `git show`, never the working tree, comments
blanked. A count-0 root is introduced in `tests/` where a declaration
  (a) gives a root its count-0 disjunct as a tuple (`.inr ⟨⟨…⟩, …⟩` with a
      deletion-list conjunct after it), the form of that arm in the six
      reach sets, `CallStableReach` and the lift premises' global roots;
  (b) gives `.root (.inr h)` from a hypothesis `h` (`hyp` if `h`'s binder
      states a count `= 0`, else `unresolved`);
  (c) names a persistent lender (`Lender.persistent`, `.persistent [`,
      `.persistent chain`).
A library theorem's states are bound, so it carries a root only from its
hypotheses, a fixture of `tests/` supplying it; those doing (a)-(c) are
counted at the end. For each introduction in the closure of a final test
declaration (an `example`, or one no other test declaration names) that
names a C-class arm (`OwnStepS`, `OwnStepM`, `OwnRefx`, `RefSwapDom`,
`ILiftsP`, `ILiftsR`, `CallLand`, `OwnPrimStep`, `OwnSlotWrite`, a lift
premise, `IRestartsP`, `IRestartsR`, `IRestartsRLe`, `CallLoan`,
`CallStableReach`, the own get and thunk runs) it
prints the introduction, flagged `C` if it or a declaration naming it names
such an arm, and `mark`/`assumed` if its own closure builds an environment
marking or an assumed step, then those final declarations. Closures: for
the final declarations, a name resolved against every test declaration's
full name and its suffixes (a superset); for the flags, against its own
file, its opened namespaces and qualified names, not a superset (dot
notation, `export`, `open ... in`, notation and `simp` sets can drop a
dependency). A text pattern: a root given by tactic search alone (`simp`,
`decide`, `right`), as a disjunction passed through (`h.imp`), or by a
library helper from heap and count facts is missed; and where a fixture's
count-0 object came from is not checked: a fixture written as the state
after an assumed step (GetWindow's `sJ`, after `loadI`) is an entry
state, its object published only by PERSIST-REACH's definition.
"""
import re
import subprocess
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else '.'
COMMIT = sys.argv[2] if len(sys.argv) > 2 else '61e71096'


def git(*a):
    return subprocess.run(['git', '-C', ROOT, *a], capture_output=True, text=True, check=True).stdout


def blank(t):
    t = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), t, flags=re.S)
    return re.sub(r'--[^\n]*', lambda m: ' ' * len(m.group(0)), t)


DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*'
                  r'(theorem|lemma|example|def|abbrev|instance|structure|inductive|class|opaque)\b\s*([^\s:({\[⦃]*)', re.M)
files = [f for f in git('ls-tree', '-r', '--name-only', COMMIT).split()
         if f.endswith('.lean') and f.startswith(('LeanObjectModel/', 'tests/'))]
NS = re.compile(r'^(namespace|end)\b[ \t]*([\w.\'₀-₉]*)', re.M)
decls = []
for f in files:
    t = blank(git('show', f'{COMMIT}:{f}'))
    ms = list(DECL.finditer(t))
    nss = [(m.start(), m.group(1), m.group(2)) for m in NS.finditer(t)]
    for i, m in enumerate(ms):
        e = ms[i + 1].start() if i + 1 < len(ms) else len(t)
        ln = t.count('\n', 0, m.start()) + 1
        stack = []
        for pos, kw, nm in nss:
            if pos > m.start():
                break
            if kw == 'namespace':
                stack.append(nm)
            elif stack and kw == 'end' and nm and stack[-1].split('.')[-1] == nm.split('.')[-1]:
                stack.pop()
        name = m.group(2) or f'example@{ln}'
        decls.append(dict(file=f, line=ln, kind=m.group(1), name=name,
                          full='.'.join(stack + [name]), body=t[m.start():e], test=f.startswith('tests/')))

TUPLE = re.compile(r'(?:\.inr|Or\.inr)\s*⟨\s*⟨[^⟩]{0,240}⟩\s*,[^⟩]{0,200}?(?:∉|not_mem|\.D\b|\bhD\b)')
HYP = re.compile(r'\.root\s*\(\s*(?:\.inr|Or\.inr)\s+([^\s()⟨⟩]+)\s*\)')
LEND = re.compile(r'Lender\.persistent\b|\.persistent\s*(?:\[|chain\b)')
ZERO = re.compile(r'rc\s*=\s*0|rc\s*≤\s*0')


CARM = re.compile(r'\b(OwnStepS|OwnStepM|OwnRefx|RefSwapDom|ILiftsP|ILiftsR|CallLand|OwnPrimStep|OwnSlotWrite|'
                  r'LiftStepOK|LiftEntry|LiftAt|LiftAtLe|RestartOK|RunOK|IRestartsP|IRestartsR|IRestartsRLe|CallLoan|CallStableReach|'
                  r'ThunkGetOwn|ThunkForceOwn|OwnGet|ownRun\w*)\b')
MARK = re.compile(r'\bEnvMark\b|\bmarkPersistent\b')
IC = {}


def intro(d):
    if id(d) in IC:
        return IC[id(d)]
    out = IC[id(d)] = []
    for m in TUPLE.finditer(d['body']):
        out.append(('tuple', m.start()))
    for m in HYP.finditer(d['body']):
        h = m.group(1)
        if h == 'rfl':
            continue
        b = re.search(r'[(\s{]' + re.escape(h) + r'\s*:([^:=]{0,300})', d['body'])
        out.append(('hyp ' + h if b and ZERO.search(b.group(1)) else 'unresolved ' + h, m.start()))
    for m in LEND.finditer(d['body']):
        out.append(('lender', m.start()))
    return out


AC = {}


def arms_of(d):
    if id(d) not in AC:
        AC[id(d)] = ({m.group(1) for m in CARM.finditer(d['body'])}, bool(MARK.search(d['body'])))
    return AC[id(d)]


LC = {}


def lib_uses_c(d):
    if id(d) not in LC:
        LC[id(d)] = lib_uses(d)
    return LC[id(d)]


lib_short = {}
for d in decls:
    if not d['test']:
        lib_short.setdefault(d['name'].split('.')[-1], []).append(d)
libR0 = {d['name']: d for d in decls if not d['test'] and d['kind'] in ('theorem', 'lemma') and intro(d)}
TOK = re.compile(r'[A-Za-z_][\w.\'₀-₉]*')
toks = {id(d): set(TOK.findall(d['body'])) for d in decls if d['test']}


def lib_uses(d):
    out = set()
    for w in toks[id(d)]:
        if w in libR0:
            out.add(w)
            continue
        s = w.split('.')[-1]
        c = lib_short.get(s, [])
        if len(c) == 1 and c[0]['name'] in libR0:
            out.add(c[0]['name'])
    return out


tshort = {}
for d in decls:
    if d['test'] and d['kind'] != 'example':
        parts = d['full'].split('.')
        for j in range(len(parts)):
            tshort.setdefault('.'.join(parts[j:]), []).append(d)
idx = {id(d): d for d in decls}


def refs(d):
    out = set()
    for w in toks[id(d)]:
        c = tshort.get(w, ())
        if not c:
            c = [x for x in tshort.get(w.split('.')[-1], ()) if x['file'] == d['file']]
        for x in c:
            if x is not d:
                out.add(id(x))
    return out


R = {id(d): refs(d) for d in decls if d['test']}
OPEN = re.compile(r'^open\s+([^\n(]+)', re.M)
opens = {}
for f in files:
    if f.startswith('tests/'):
        t = blank(git('show', f'{COMMIT}:{f}'))
        opens[f] = {w for m in OPEN.finditer(t) for w in m.group(1).split() if w[0].isupper()}


def refs_tight(d):
    out = set()
    op = opens.get(d['file'], set())
    for w in toks[id(d)]:
        c = [x for x in tshort.get(w, ()) if x['file'] == d['file'] or '.' in w
             or any(x['full'] == o + '.' + w or x['full'].endswith('.' + o + '.' + w) for o in op)]
        if not c:
            c = [x for x in tshort.get(w.split('.')[-1], ()) if x['file'] == d['file']]
        for x in c:
            if x is not d:
                out.add(id(x))
    return out


RT = {id(d): refs_tight(d) for d in decls if d['test']}


def closure_tight(d):
    seen = {id(d)}
    st = [id(d)]
    while st:
        for y in RT[st.pop()]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    return [idx[i] for i in seen]


def closure(d):
    seen = {id(d)}
    st = [id(d)]
    while st:
        for y in R[st.pop()]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    return [idx[i] for i in seen]


referenced = set()
for d in decls:
    if d['test']:
        referenced |= R[id(d)]
tops = [d for d in decls if d['test'] and d['kind'] in ('theorem', 'lemma', 'example')
        and (d['kind'] == 'example' or id(d) not in referenced)]
groups = {}
for d in tops:
    cl = closure(d)
    arms = sorted(set().union(*(arms_of(x)[0] for x in cl)))
    if not arms:
        continue
    mk = any(arms_of(x)[1] for x in cl)
    for x in cl:
        for k, _ in intro(x):
            groups.setdefault((x['file'], x['line'], x['full'], k.split()[0]), []).append((d, arms, mk))
lib_used = {}
for d in tops:
    for x in closure(d):
        for w in lib_uses_c(x):
            lib_used.setdefault(w, set()).add(id(d))
users = {}
for d in decls:
    if d['test']:
        for y in R[id(d)]:
            users.setdefault(y, []).append(d)
byfull = {}
for d in decls:
    if d['test']:
        byfull.setdefault((d['file'], d['line']), d)
EMARK = re.compile(r'\.markPersistent\b|EnvStepP\.mark\b|\.mark\s*\(s\'')
ASSUMED = re.compile(r'EnvStepP\.assumed\b|\.assumed\b')
print(f'witness_roots: at {COMMIT}, {len(decls)} declarations read, {len(tops)} final test declarations')
print('flags: C = it or a direct user names a C-class arm; mark/assumed = its closure (names resolved in its own file, its opened namespaces or by a qualified name) builds an environment marking or an assumed step')
for (f, l, n, k), ws in sorted(groups.items()):
    x = byfull[(f, l)]
    cu = bool(arms_of(x)[0]) or any(arms_of(u)[0] for u in users.get(id(x), ()))
    cl = closure_tight(x)
    fl = [t for t, b in (('C', cu), ('mark', any(EMARK.search(y['body']) for y in cl)),
                          ('assumed', any(ASSUMED.search(y['body']) for y in cl))) if b]
    print(f'{f}:{l} {n}  ({k}) [{" ".join(fl)}]')
    seen = set()
    for d, arms, mk in sorted(ws, key=lambda w: (w[0]['file'], w[0]['line'])):
        if id(d) in seen:
            continue
        seen.add(id(d))
        print(f"    {d['file']}:{d['line']} {d['kind']} {d['full']}  arms: {', '.join(arms)}"
              + ('  environment marking named' if mk else ''))
print('library theorems introducing one, over bound states, named by final test declarations:')
for w in sorted(lib_used):
    print(f'    {w}: {len(lib_used[w])}')
print(f'witness_roots: {len(groups)} introductions in test closures with a C-class arm')
