#!/usr/bin/env python3
"""Check that a proof-only refactor of a Lean file keeps every statement's text.

Usage: python3 scripts/check_statements.py OLD.lean NEW.lean
       python3 scripts/check_statements.py --self-test FILE.lean
       python3 scripts/check_statements.py --umbrella LeanObjectModel.lean OLD NEW MODULE...
       python3 scripts/check_statements.py --umbrella-self-test FILE.lean

Each top-level item of OLD (a declaration with its docstring, a comment,
a command) must appear in NEW, in the same order and under the same
namespace. For a theorem, its docstring and its statement (everything up
to the `:=` that ends the signature, or its first match arm) must be
byte-identical, line endings included; only the text after it may differ.
Every other item must be byte-identical. NEW may add declarations only,
not commands (a `namespace`, `section`, `end`, `open`, `set_option`, ...).

Comments and string literals are skipped when finding items and the end
of a signature. It fails closed: on a line at column 0 outside comments
that it does not recognize as the start of an item, on a command indented
inside another item, and on a theorem whose signature has a `match` (whose
arms it could take for the proof's) or whose end it cannot find. A `:=`
that a `let` or `have` in the signature opened is the binding's.

This checks the source text; `tools/StatementDump.lean` checks the
elaborated statements (dump both trees and compare the dumps).

Prints the theorems whose proofs changed and the declarations added, then
`OK` and exits 0, or the first problem and exits 1.

`--umbrella` is a separate, stricter comparison for the project root
module only (`LeanObjectModel.lean`, named by its repo-relative path as an
explicit opt-in; OLD and NEW may be snapshots at any path): NEW must be
OLD's bytes exactly with only complete, standalone
`public import LeanObjectModel.X` lines inserted in the import header
(OLD must be an import-only root module: its leading comment, `module`,
then plain, unquoted `public import LeanObjectModel.X` lines and nothing
else; any other OLD fails), each
of a MODULE newly added in the audited change (the arguments after NEW),
none already imported or inserted twice, OLD's import order kept. Any
other difference (a deletion, a replacement, a modifier, a declaration or
command) fails. The ordinary comparison above is unchanged: it rejects an
added import, as any added command."""
import re
import sys

TOP = re.compile(r'(theorem|abbrev|def|structure|inductive|instance|lemma|class|opaque|axiom|@\[|end\b|'
                 r'namespace |section|noncomputable|open |variable|set_option|attribute|macro|syntax|'
                 r'private|protected|public|module|import|universe|#)')
# commands that do not occur indented inside a declaration of this repository
IND = re.compile(r'(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque|axiom|'
                 r'namespace|section|end|variable|set_option|attribute|macro|syntax|universe|'
                 r'export|noncomputable|module|import)\b|@\[|#\w')
DECL = re.compile(r'(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |public )*'
                  r'(theorem|abbrev|def|structure|inductive|instance|lemma|class|opaque|axiom) (\S+)')


class Fail(Exception):
    pass


def code_mask(t):
    """For each character of t, whether it is code: not inside a comment
    (`--` to the end of the line, or `/- -/`, nested) or a string literal."""
    m = [True] * len(t)
    i, n, depth = 0, len(t), 0
    while i < n:
        if depth:
            if t.startswith('/-', i):
                depth += 1
                m[i] = m[i + 1] = False
                i += 2
            elif t.startswith('-/', i):
                depth -= 1
                m[i] = m[i + 1] = False
                i += 2
            else:
                m[i] = False
                i += 1
        elif t.startswith('/-', i):
            depth = 1
            m[i] = m[i + 1] = False
            i += 2
        elif t.startswith('--', i):
            while i < n and t[i] != '\n':
                m[i] = False
                i += 1
        elif t[i] == '"':
            m[i] = False
            i += 1
            while i < n and t[i] != '"':
                if t[i] == '\\':
                    m[i] = False
                    i += 1
                if i < n:
                    m[i] = False
                i += 1
            if i < n:
                m[i] = False
                i += 1
        else:
            i += 1
    return m


class Src:
    def __init__(self, path=None, text=None):
        if text is None:
            with open(path, newline='') as f:
                text = f.read()
        self.t = text
        self.lines = self.t.split('\n')
        self.mask = code_mask(self.t)
        self.off = [0]
        for L in self.lines:
            self.off.append(self.off[-1] + len(L) + 1)

    def code(self, k):
        return k >= len(self.mask) or self.mask[k]

    def in_comment(self, i):
        """Whether line i starts inside a block comment."""
        return i > 0 and not self.code(self.off[i] - 1)


def items(src):
    """Top-level items as (key, head, body, is_decl): head is the docstring
    and statement of a theorem, or the whole text of another item; key
    carries the enclosing namespace."""
    lines, n = src.lines, len(src.lines)
    starts = []
    i = 0
    while i < n:
        L = lines[i]
        if src.in_comment(i):
            i += 1
            continue
        if L.startswith('/-'):
            j = i
            while j + 1 < n and not src.code(src.off[j + 1] - 1):
                j += 1
            starts.append((i, 'doc' if L.startswith('/--') else 'com', j))
            i = j + 1
            continue
        if L and not L[0].isspace():
            if src.code(src.off[i]):
                if not TOP.match(L):
                    raise Fail('unrecognized line %d at column 0: %s' % (i + 1, L[:100]))
                starts.append((i, 'cmd', i))
        elif L.strip():
            k = len(L) - len(L.lstrip())
            if src.code(src.off[i] + k) and IND.match(L, k):
                raise Fail('an indented command at line %d: %s' % (i + 1, L[:100]))
        i += 1
    groups = []
    k = 0
    while k < len(starts):
        s, kind, de = starts[k]
        if kind == 'doc' and k + 1 < len(starts) and starts[k + 1][0] == de + 1:
            groups.append((s, de + 1))
            k += 2
        else:
            groups.append((s, s))
            k += 1
    out = []
    ns = []
    for idx, (s, d) in enumerate(groups):
        e = groups[idx + 1][0] if idx + 1 < len(groups) else n
        while e > d + 1 and lines[e - 1].strip() == '':
            e -= 1
        text = '\n'.join(lines[s:e])
        first = lines[d]
        if first.startswith('namespace '):
            ns.append(first.split()[1])
        elif re.match(r'section\b', first):
            ns.append(None)
        elif re.match(r'end\b', first) and ns:
            ns.pop()
        scope = '.'.join(x for x in ns if x)
        m = DECL.match(first)
        if m and m.group(1) in ('theorem', 'lemma'):
            head = src.t[src.off[s]:stmt_end(src, d, e)]
            out.append(((scope, m.group(1), m.group(2)), head, text[len(head):], True))
        elif m:
            out.append(((scope, m.group(1), m.group(2)), text, '', True))
        else:
            out.append(((scope, 'item', text), text, '', False))
    return out


def stmt_end(src, d, e):
    """Offset (in the file) just after the `:=` ending the signature of the
    theorem at line d, or of its first match arm (`|` at a line's start),
    comments and strings skipped. A `:=` that a `let` or `have` at its depth
    opened is the binding's, not the end."""
    t = src.t
    a, b = src.off[d], min(src.off[e], len(t))
    depth = 0
    pending = []
    j = a
    while j < b:
        if not src.code(j):
            j += 1
            continue
        ch = t[j]
        word = j == a or not (t[j - 1].isalnum() or t[j - 1] in "_.'")
        if depth == 0 and not pending and ch == '\n' and t.startswith('\n  |', j):
            return j
        if ch in '([{⦃⟨':
            depth += 1
        elif ch in ')]}⦄⟩':
            depth -= 1
            pending = [x for x in pending if x <= depth]
        elif t.startswith(':=', j) and t[j - 1] != ':':
            if pending and pending[-1] == depth:
                pending.pop()
            elif depth == 0:
                return j + 2
            j += 2
            continue
        elif word and re.match(r'match\b', t[j:j + 6]):
            raise Fail('a match in the signature of the theorem at line %d: cannot tell its arms '
                       'from the proof\'s' % (d + 1))
        elif word and re.match(r'(let|have)\s', t[j:j + 5]):
            pending.append(depth)
        j += 1
    raise Fail('no end of signature for the theorem at line %d' % (d + 1))


def show(key):
    scope, kind, name = key
    if kind == 'item':
        name = name.split('\n')[0][:80]
    return '%s %s%s' % (kind, scope + '::' if scope else '', name)


def compare(old_src, new_src, quiet=False):
    old = items(old_src)
    new = items(new_src)
    j = 0
    changed, added = [], []

    def add(it):
        if not it[3]:
            raise Fail('NEW adds a command, not a declaration: ' + show(it[0]))
        added.append(it[0])

    for key, head, body, _ in old:
        while j < len(new) and new[j][0] != key:
            add(new[j])
            j += 1
        if j == len(new):
            raise Fail('missing or out of order in NEW: ' + show(key))
        nkey, nhead, nbody, _ = new[j]
        if nhead != head:
            raise Fail('statement changed: %s\n--- old\n%s\n--- new\n%s' % (show(key), head, nhead))
        if nbody != body:
            changed.append(key)
        j += 1
    for it in new[j:]:
        add(it)
    if quiet:
        return 0
    print('proofs replaced (%d):' % len(changed))
    for k in changed:
        print('  ', show(k))
    print('declarations added (%d):' % len(added))
    for k in added:
        print('  ', show(k))
    print('items checked: %d; OK' % len(old))
    return 0


def self_test(path):
    """Mutations of a real file the check must reject, and the file against
    itself, which it must accept."""
    with open(path, newline='') as f:
        s = f.read()
    end = s.rindex('\nend ')
    tail = lambda x: s[:end] + '\n' + x + s[end:]

    def thm(name):
        k = s.index('\ntheorem ' + name + ' ') + 1
        return k, s.index('\n\n', k)
    # the first theorem whose statement spans lines
    first = re.search(r'\ntheorem (\S+) (?:(?!:=)[^\n])*\n', s).group(1)
    k, e = thm(first)
    j = s.index(':=', k)
    nl = s.index('\n', k)
    cases = {
        'a changed statement': (s, s[:j] + ' ' + s[j:]),
        'a let in the statement': (tail('theorem zz : let n := (0 : Nat); n = 0 := rfl\n'),
                                   tail('theorem zz : let n := (1 : Nat); n = 1 := rfl\n')),
        'an opaque after a theorem': (tail('opaque fooZ : Nat := 0\n'), tail('opaque fooZ : Bool := true\n')),
        'a theorem moved into a namespace': (s, s[:k] + 'namespace Zq\n\n' + s[k:e] + '\n\nend Zq' + s[e:]),
        'an indented command': (s, s[:e] + '\n  set_option pp.universes true' + s[e:]),
        'a theorem commented out': (s, s[:k] + '/-\n' + s[k:e] + '\n-/' + s[e:]),
        'a := in a comment in the statement': (tail('theorem zc : /- := -/ True := trivial\n'),
                                                tail('theorem zc : /- := -/ True ∧ True := ⟨trivial, trivial⟩\n')),
        'a match in the statement': (tail('theorem zm (n : Nat) : match n with\n  | 0 => True\n  | _ => True := by\n  cases n <;> trivial\n'),
                                     tail('theorem zm (n : Nat) : match n with\n  | 0 => False\n  | _ => True := by\n  cases n <;> trivial\n')),
        'a CRLF in the statement': (s, s[:nl] + '\r' + s[nl:]),
        'an added import': (s, s.replace('\nmodule\n', '\nmodule\n\npublic import LeanObjectModel.Basic\n', 1)
                            if '\nmodule\n' in s else 'public import LeanObjectModel.Basic\n' + s),
        'an added set_option': (s, tail('set_option pp.all true\n')),
    }
    ok = compare(Src(text=s), Src(text=s), quiet=True) == 0
    print('self-test: the file against itself:', 'accepted' if ok else 'REJECTED')
    for name, (a, b) in cases.items():
        try:
            compare(Src(text=a), Src(text=b), quiet=True)
            print('self-test: %s: ACCEPTED' % name)
            ok = False
        except Fail as e:
            print('self-test: %s: rejected (%s)' % (name, str(e).split('\n')[0][:70]))
    return 0 if ok else 1


UMBRELLA = 'LeanObjectModel.lean'
UMB_IMPORT = re.compile(r"public import (LeanObjectModel(?:\.[A-Za-z_][A-Za-z0-9_']*)+)")
UMB_ANY_IMPORT = re.compile(r'(?:public )?(?:meta )?import (\S+)')


def umb_header(old):
    """OLD's import header, as the line range `first, end`. OLD must be an
    import-only root module, of exactly this form: a leading comment, a
    line `/-`, lines with no comment delimiter, and a line `-/`, blank lines, a `module`
    line, blank lines, then contiguous `public import LeanObjectModel.X`
    lines with plain (unquoted) names, then at most blank lines. Anything
    else (another import form, a quoted name, a comment, a blank line
    between imports, a command) fails, so no later line can continue or
    extend the header."""
    k = 0
    if not old or old[0] != '/-':
        raise Fail('OLD does not start with its leading comment, a `/-` line')
    k = 1
    while k < len(old) and old[k] != '-/':
        if '/-' in old[k] or '-/' in old[k]:
            raise Fail('OLD line %d: a comment delimiter inside the leading comment' % (k + 1))
        k += 1
    k += 1
    while k < len(old) and old[k] == '':
        k += 1
    if k >= len(old) or old[k] != 'module':
        raise Fail('OLD has no `module` line after its leading comment')
    k += 1
    while k < len(old) and old[k] == '':
        k += 1
    first = k
    while k < len(old) and UMB_IMPORT.fullmatch(old[k]):
        k += 1
    if k == first:
        raise Fail('OLD has no import header')
    end = k
    for k in range(end, len(old)):
        if old[k] != '':
            raise Fail('OLD line %d is not part of an import-only root module: %r'
                       % (k + 1, old[k][:100]))
    return first, end


def umbrella(rel, old_text, new_text, allowed, quiet=False):
    """The strict comparison of the project root module (see the module
    docstring): NEW is OLD with only allowed import lines inserted in the
    import header."""
    if rel != UMBRELLA:
        raise Fail('--umbrella applies to %s only, not %s' % (UMBRELLA, rel))
    if not allowed:
        raise Fail('--umbrella needs the modules newly added in the audited change')
    old = old_text.split('\n')
    new = new_text.split('\n')
    first, end = umb_header(old)  # OLD's import lines are old[first:end]
    imported = {UMB_IMPORT.fullmatch(L).group(1) for L in old[first:end]}
    inserted = []
    i = 0
    for k, L in enumerate(new):
        if i < len(old) and L == old[i]:
            i += 1
            continue
        m = UMB_IMPORT.fullmatch(L)
        if not m:
            raise Fail('NEW line %d is neither OLD\'s next line nor an inserted import: %r'
                       % (k + 1, L[:100]))
        mod = m.group(1)
        if not first <= i <= end:
            raise Fail('NEW line %d inserts an import outside the import header: %s' % (k + 1, mod))
        if mod not in allowed:
            raise Fail('NEW line %d imports %s, not a module added in the audited change' % (k + 1, mod))
        if mod in imported:
            raise Fail('NEW line %d imports %s, already imported' % (k + 1, mod))
        imported.add(mod)
        inserted.append(mod)
    if i != len(old):
        raise Fail('OLD line %d is missing or changed in NEW: %r' % (i + 1, old[i][:100]))
    if quiet:
        return 0
    print('imports inserted (%d):' % len(inserted))
    for mod in inserted:
        print('  ', mod)
    print('umbrella: OLD reproduced exactly but for the inserted imports; OK')
    return 0


def umbrella_self_test(path):
    """The umbrella check on a real snapshot: the snapshot with one allowed
    import inserted must pass; that same edit with a declaration appended,
    and an old import deleted or replaced, must fail; so must a duplicate, a
    disallowed module, a modifier, an insertion before or after the header,
    an unparsable name; and so must any OLD that is not an import-only root
    module (a quoted import, an insertion in a later string after an
    import-shaped line or inside a quoted name continued on the next line,
    a re-export of a module imported privately after a blank line, a
    nested or doc leading comment). An
    insertion just before the first import must pass. And the
    ordinary comparison still rejects the allowed edit itself."""
    with open(path, newline='') as f:
        s = f.read()
    lines = s.split('\n')
    first, end = umb_header(lines)
    last = end - 1
    mod = 'LeanObjectModel.UmbrellaSelfTestProbe'
    allowed = {mod}

    def ins(at, *new):
        return '\n'.join(lines[:at] + list(new) + lines[at:])
    good = ins(last + 1, 'public import ' + mod)
    ok = True
    try:
        umbrella(UMBRELLA, s, good, allowed, quiet=True)
        print('umbrella self-test: one allowed import inserted: accepted')
    except Fail as e:
        print('umbrella self-test: one allowed import inserted: REJECTED (%s)' % e)
        ok = False
    old_mod = UMB_IMPORT.fullmatch(lines[first]).group(1)
    rawimp = 'public import ' + old_mod + '\n'
    raw = s + ('' if s.endswith('\n') else '\n') + 'def umbrellaStr : String := r"\n' + rawimp + '"\n'
    at = raw.rindex(rawimp) + len(rawimp)  # inside the string only
    probe = 'public import ' + mod

    def ins_in(text, k, *new):
        tl = text.split('\n')
        return '\n'.join(tl[:k] + list(new) + tl[k:])
    # an OLD whose last import's name is quoted and continued on the next line
    split_old = '\n'.join(lines[:last + 1] + ['public import LeanObjectModel.\u00abSplit', 'Probe\u00bb']
                          + lines[last + 1:])
    # an OLD whose leading comment nests one, its inner `-/` on a line of
    # its own, then a header-shaped block inside the outer comment
    nest_old = '\n'.join(['/-', '/- inner', '-/', 'module', '', 'public import ' + old_mod, '-/']
                         + lines[lines.index('-/') + 1:])
    # an OLD with a private import of the probe after a blank line
    priv_old = s + ('' if s.endswith('\n') else '\n') + '\nimport ' + mod + '\n'
    glines = good.split('\n')
    cases = {
        'the allowed import plus a def': good + ('' if good.endswith('\n') else '\n') +
            'def umbrellaProbe : Nat := 0\n',
        'the allowed import plus an old import deleted':
            '\n'.join(glines[:first] + glines[first + 1:]),
        'the allowed import plus an old import replaced':
            '\n'.join(glines[:first] + ['public import ' + mod + 'Other'] + glines[first + 1:]),
        'the allowed import twice': ins(last + 1, 'public import ' + mod, 'public import ' + mod),
        'a module not added in the change': ins(last + 1, 'public import LeanObjectModel.NotAdded'),
        'an already imported module': (ins(last + 1, 'public import ' + old_mod), {mod, old_mod}),
        'a modifier on the import': ins(last + 1, 'public meta import ' + mod),
        'a plain import': ins(last + 1, 'import ' + mod),
        'an import before the header': ins(0, 'public import ' + mod),
        'an import after the header': s + ('' if s.endswith('\n') else '\n') + '\npublic import ' + mod + '\n',
        'a trailing space on the import': ins(last + 1, 'public import ' + mod + ' '),
        'an already imported module, quoted there':
            (s.replace('public import ' + old_mod + '\n',
                       'public import ' + old_mod.rsplit('.', 1)[0] + '.\u00ab' +
                       old_mod.rsplit('.', 1)[1] + '\u00bb\n', 1),
             None, {mod, old_mod}),
        'a component Lean cannot parse': (ins(last + 1, 'public import LeanObjectModel.1'),
                                          {'LeanObjectModel.1'}),
        'an import inside a later string after an import-shaped line':
            (raw, raw[:at] + probe + '\n' + raw[at:], allowed),
        'an import inside a quoted name continued on the next line':
            (split_old, ins_in(split_old, last + 2, probe), allowed),
        'an import inside a nested leading comment':
            (nest_old, ins_in(nest_old, 6, probe), allowed),
        'a doc comment as the leading comment':
            ('/-!' + s[2:], ins_in('/-!' + s[2:], last + 1, probe), allowed),
        'a second comment opener on the first line':
            ('/- /-' + s[2:], ins_in('/- /-' + s[2:], last + 1, probe), allowed),
        'a re-export of a module imported privately after a blank line':
            (priv_old, ins_in(priv_old, last + 1, probe), allowed),
    }
    for name, b in cases.items():
        if isinstance(b, tuple) and len(b) == 3:
            a, b, al = b
            if b is None:  # the quoted spelling is OLD's; NEW adds the plain one
                a_lines = a.split('\n')
                b = '\n'.join(a_lines[:last + 1] + ['public import ' + old_mod] + a_lines[last + 1:])
        else:
            a = s
            b, al = b if isinstance(b, tuple) else (b, allowed)
        try:
            umbrella(UMBRELLA, a, b, al, quiet=True)
            print('umbrella self-test: %s: ACCEPTED' % name)
            ok = False
        except Fail as e:
            print('umbrella self-test: %s: rejected (%s)' % (name, str(e).split('\n')[0][:70]))
    try:
        umbrella(UMBRELLA, s, ins(first, 'public import ' + mod), allowed, quiet=True)
        print('umbrella self-test: an allowed import before the first one: accepted')
    except Fail as e:
        print('umbrella self-test: an allowed import before the first one: REJECTED (%s)' % e)
        ok = False
    try:
        umbrella('LeanObjectModel/Basic.lean', s, good, allowed, quiet=True)
        print('umbrella self-test: another path: ACCEPTED')
        ok = False
    except Fail as e:
        print('umbrella self-test: another path: rejected (%s)' % str(e)[:70])
    try:
        compare(Src(text=s), Src(text=good), quiet=True)
        print('umbrella self-test: the ordinary comparison of the allowed edit: ACCEPTED')
        ok = False
    except Fail as e:
        print('umbrella self-test: the ordinary comparison of the allowed edit: rejected (%s)'
              % str(e)[:70])
    return 0 if ok else 1


def main():
    if sys.argv[1] == '--self-test':
        return self_test(sys.argv[2])
    if sys.argv[1] == '--umbrella-self-test':
        return umbrella_self_test(sys.argv[2])
    if sys.argv[1] == '--umbrella':
        rel, old, new = sys.argv[2:5]
        with open(old, newline='') as f:
            old_text = f.read()
        with open(new, newline='') as f:
            new_text = f.read()
        return umbrella(rel, old_text, new_text, set(sys.argv[5:]))
    return compare(Src(sys.argv[1]), Src(sys.argv[2]))


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Fail as e:
        print('FAIL:', e)
        sys.exit(1)
