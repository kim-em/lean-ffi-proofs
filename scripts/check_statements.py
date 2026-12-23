#!/usr/bin/env python3
"""Check that a proof-only refactor of a Lean file keeps every statement's text.

Usage: python3 scripts/check_statements.py OLD.lean NEW.lean
       python3 scripts/check_statements.py --self-test FILE.lean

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

This checks the source text; `scripts/StatementDump.lean` checks the
elaborated statements (dump both trees and compare the dumps).

Prints the theorems whose proofs changed and the declarations added, then
`OK` and exits 0, or the first problem and exits 1."""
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


def main():
    if sys.argv[1] == '--self-test':
        return self_test(sys.argv[2])
    return compare(Src(sys.argv[1]), Src(sys.argv[2]))


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Fail as e:
        print('FAIL:', e)
        sys.exit(1)
