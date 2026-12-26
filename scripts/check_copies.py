#!/usr/bin/env python3
"""Check that the split-increment relations copy the legacy ones exactly.

Usage: python3 scripts/check_copies.py [ROOT]
       python3 scripts/check_copies.py --self-test [ROOT]
       python3 scripts/check_copies.py --show NAME [ROOT]
       python3 scripts/check_copies.py --write-pins [ROOT]
       LOM_LEAN4_SRC=<lean4 checkout> python3 scripts/check_copies.py --write-port [ROOT]

OPSPLIT 3's relations (`PrimX`, `EnvPrimX`, `PendStepX`, `EnvStepX`,
`OwnStepS`, `OtherStepT`) restate the legacy relations of
LeanObjectModel/RelySteps.lean (`Prim`, `EnvPrim`, `PendStep`, `EnvStepP`,
`OwnStepM`, `OtherStepP`) arm by arm and field by field, with a few
intended differences (docs/TRUST.md, *Copied relations*). ASSUMED-BACKING's
lift chain over a rely step (`MarkSegmentR`, `MarkFailSegmentR`, `ILiftsR`,
`IEnvStepsR`, `ILiftTraceR`, `IRestartsR`, LeanObjectModel/RelyBacked.lean)
restates the `…P` definitions of LeanObjectModel/CallLiftI.lean, its
parameter `R : RelyStep` standing for `OtherStepP A Ψ Q P hf` (its binder
removed, then `R` renamed); a definition by equations is compared as its
equations, in order, one part, the column of each line starting with `|`
kept (Lean attaches an alternative by its column). A declaration holding a
string or char literal is refused (a literal's contents are not compared). A declaration ends at the next line at column 0, which
must start a known command (`NEXT_CMD`, its keyword followed by a space, a `:` or the
line's end, so an identifier extending a keyword is not one): a continuation there (`where`, `termination_by`,
a constructor `|`, ...) would not be compared, and is refused. No copy may name a rename's target itself
(`Prim` in a constructor of `PrimX`), since it would then be compared as if it
named the rename's source. Lean does not
see that they are copies, so a change to a legacy relation would leave its
copy behind unnoticed. This check makes that impossible:

- each declaration is parsed into its header (everything before the first
  constructor or field: binders, type, result) and its parts (an
  inductive's constructors, a structure's fields, a definition's body), by
  name and in order; comments and docstrings are dropped and whitespace is
  collapsed (formatting is not meaning, and a docstring is not trusted
  text the copy needs to repeat);
- each copied part, literal or edited, and each header is compared with
  the *current* legacy text (an edited part: the current legacy text with
  its edits applied, each of which must still apply exactly once), so a
  copy that has not followed a change on main fails whatever the pins say;
- every legacy part and header is pinned: its normalized text's SHA-256 is
  recorded below, so any change on main to an arm or field that a copy
  depends on, copied literally or intentionally modified or dropped, fails
  here until the copy and its pin are reviewed together;
- the copy must consist of the legacy parts, in their order, each literal
  or with its declared edit, the dropped ones left out, and the declared
  new parts (anywhere among them); nothing else. A copied part's text, after the relation's
  declared renames (its own name and parameter list, in the result types),
  must equal the legacy part's text after its declared edits;
- docs/TRUST.md's *Copied relations* table lists exactly the declared
  edits, drops and additions.

A changed `scripts/check_copies.pins` in a change is a review signal: a
legacy relation changed, and every copy of it is to be re-read against
it, its edited and dropped parts included (which a literal comparison
cannot judge). `--write-pins` refuses while a copy fails the comparison.

Edits are exact substring replacements on the normalized text, each of
which must apply exactly once. Prints a line per relation and `OK` and
exits 0, or the problems and exits 1. `--self-test` checks that mutated
trees (a drift of a copied arm, a change on main to a modified arm, a
field name with an underscore changed, the copy's instance binder
changed, a part added, reordered or dropped, a stale TRUST row) are
rejected, each for its reason, and that changes of form (a rewrapped arm,
a docstring, a comment) are accepted. `--show NAME` prints a
declaration's parts and their pins; `--write-pins` records the current
legacy pins, after a change on main has been reviewed against the copy."""
import hashlib
import os
import re
import shutil
import sys
import tempfile

LEGACY = 'LeanObjectModel/RelySteps.lean'

# Each copied relation: (copy, copy file, legacy, kind, renames, edits,
# drops, additions). `renames` apply to the whole copy's text (header and
# parts) before comparing: its own name and its parameters. `edits` map a
# part name (or `<header>`) to (old, new) replacements applied to the
# legacy text. `drops` are legacy parts the copy leaves out; `additions`
# are the copy's own parts, after the copied ones.
# A mark segment's copy drops `P` (it enters only through `R`), and `GRun`'s
# environment argument is `R` where the legacy text parenthesizes `OtherStepP`.
_SEG_EDITS = {'<header>': [('(Q₀ Q P : Nat → Prop)', '(Q₀ Q : Nat → Prop)')],
              '<body>': [('(OtherStepP A Ψ Q P hf)', 'OtherStepP A Ψ Q P hf')]}

SPEC = [
    dict(copy='PrimX', file='LeanObjectModel/EnvStepX.lean', legacy='Prim', kind='inductive',
         renames=[('PrimX', 'Prim')],
         edits={
             'incRefN': [('CountWordAt A s.V s.rd a → IncCountApart s.V a → n < 2 ^ 64 →',
                          'CountWordAt A s.V s.rd a → IncCountApart s.V a → n < 2 ^ 64 → '
                          '(n = 0 ∨ ¬ (Layout.rcSticky < o.1.rc ∧ o.1.rc < 0)) →')],
             'copyArray': [None],
             'arrayEnsure': [None],
         },
         drops=[], additions=[]),
    dict(copy='EnvPrimX', file='LeanObjectModel/EnvStepX.lean', legacy='EnvPrim', kind='def',
         renames=[('EnvPrimX', 'EnvPrim')],
         edits={'<body>': [('Prim A c p s', 'PrimX A c p s')]},
         drops=[], additions=[]),
    dict(copy='PendStepX', file='LeanObjectModel/EnvStepX.lean', legacy='PendStep', kind='inductive',
         renames=[('PendStepX', 'PendStep')],
         edits={'getInc': [None]},
         drops=['resolve', 'staleAbort'], additions=[]),
    dict(copy='EnvStepX', file='LeanObjectModel/EnvStepX.lean', legacy='EnvStepP', kind='inductive',
         renames=[('EnvStepX', 'EnvStepP')],
         edits={'prim': [('EnvPrim A c p s s\'', 'EnvPrimX A c p s s\'')],
                'pending': [('PendStep A c p s s\'', 'PendStepX A c p s s\'')],
                'mark': [('¬ s.Marked b) → s\'.pend = s.pend →',
                          '¬ s.Marked b) → (∀ t, ∀ m ∈ M, .staleCheck t m ∉ s.pend) → s\'.pend = s.pend →')]},
         drops=['stale'], additions=['staleSkip', 'land', 'writerSettle', 'writerLand']),
    dict(copy='OwnStepS', file='LeanObjectModel/OwnStepS.lean', legacy='OwnStepM', kind='inductive',
         renames=[('OwnStepS A Ψ Q Qm tid cw hf c p', 'OwnStepM A Ψ Q Qm hf c p'), ('OwnStepS', 'OwnStepM')],
         edits={'<header>': [('(Q Qm : Nat → Prop) (hf c p : Nat → Nat)',
                              '(Q Qm : Nat → Prop) (tid : Nat) (cw : Nat → Prop) [DecidablePred cw] '
                              '(hf c p : Nat → Nat)')],
                'prim': [('(step : EnvPrim A c p s.g s\'.g)', '(step : EnvPrimX A c p s.g s\'.g)'),
                         ('(idle : s.g.CallIdle) :', '(idle : s.g.CallIdle) (callWin : s\'.callWin = s.callWin) (noWin : s.callWin = none) :')],
                'alloc': [('ObjAt A s\'.g.rd x o ∧ ZeroPadded s\'.g.rd x o)',
                           'ObjAt A s\'.g.rd x o ∧ ZeroPadded s\'.g.rd x o ∨ '
                           '∃ cap rd₀, o.2 = .array cap [] ∧ (∃ n ≤ cap, WordAt s\'.g.rd (x + Layout.offSize) n) ∧ '
                           'WritesOnly rd₀ s\'.g.rd (x + Layout.offSize) 8 ∧ '
                           'ObjAt A rd₀ x o ∧ ZeroPadded rd₀ x o)'),
                          ('(pend : s\'.g.pend = s.g.pend) :', '(pend : s\'.g.pend = s.g.pend) (callWin : s\'.callWin = s.callWin) (noWin : s.callWin = none) :')],
                # the window frame (GETWIN-2): the token moves only at a get, and no
                # other own step runs inside its window
                'update': [('(keeps : UpdateKeeps y hf ((Qm, hf) :: Ψ) s.g s\'.g) :',
                            '(keeps : UpdateKeeps y hf ((Qm, hf) :: Ψ) s.g s\'.g) (callWin : s\'.callWin = s.callWin) (noWin : s.callWin = none) :')],
                'thunk': [('(pend : s\'.g.pend = s.g.pend) :', '(pend : s\'.g.pend = s.g.pend) (callWin : s\'.callWin = s.callWin) (noWin : s.callWin = none) :')],
                'refx': [('(h : OwnRefx A Ψ Q Qm hf c p s s\' x o b) :',
                          '(h : OwnRefx A Ψ Q Qm hf c p s s\' x o b) (callWin : s\'.callWin = s.callWin) (noWin : s.callWin = none) :')],
                'walk': [('(c0 : c = fun _ => 0) (p0 : p = fun _ => 0) :',
                          '(c0 : c = fun _ => 0) (p0 : p = fun _ => 0) (callWin : s\'.callWin = s.callWin) (noWin : s.callWin = none) :')]},
         drops=[], additions=['check', 'land', 'staleSkip', 'writer', 'writerSettle', 'writerLand',
                              'get']),
    dict(copy='OtherStepT', file='LeanObjectModel/OtherStepT.lean', legacy='OtherStepP', kind='structure',
         renames=[('OtherStepT', 'OtherStepP')],
         edits={'<header>': [('(Q P : Nat → Prop) (hf c p : Nat → Nat)',
                              '(Q P : Nat → Prop) (t : Nat) (cw : Nat → Prop) (hf c p : Nat → Nat)')],
                'step': [("step : EnvStepP A Ψ Q P hf c p s.g s'.g", "step : EnvStepX A Ψ Q P hf c p s.g s'.g")],
                'access': [("(PendStep A c p s.g s'.g ∧", "(OpStepX A c p s.g s'.g ∧")],
                'stores': [("(PendStep A c p s.g s'.g ∧", "(OpStepX A c p s.g s'.g ∧")],
                'pend_eq': [("PendStep A c p s.g s'.g ∨ EnvStale A c p s.g s'.g",
                             "OpStepX A c p s.g s'.g ∨ ∃ t' a n, CheckedLand A t' a n s.g s'.g")]},
         drops=[], additions=['callChecks', 'callWriters', 'checkAccess', 'callWin', 'callWinRec']),
] + [
    # ASSUMED-BACKING: the lift chain of CallLiftI.lean over a rely step `R`
    # (LeanObjectModel/RelyBacked.lean). The parameter `R : RelyStep` stands for
    # `OtherStepP A Ψ Q P hf`: its binder is removed from the copy's header and `R`
    # renamed to that, last.
    dict(copy=cp, file='LeanObjectModel/RelyBacked.lean', legacy=lg, kind=kind,
         legacy_file='LeanObjectModel/CallLiftI.lean', param='(R : RelyStep)',
         renames=[(f'{cp} A Ψ Q₀ Q P hf R', f'{lg} A Ψ Q₀ Q P hf'),
                  ('MarkSegmentR A Ψ Q₀ Q hf R', 'MarkSegmentP A Ψ Q₀ Q P hf'),
                  (cp, lg), ('R', 'OtherStepP A Ψ Q P hf')],
         edits=edits, drops=[], additions=[])
    for cp, lg, kind, edits in [
        ('MarkSegmentR', 'MarkSegmentP', 'def', _SEG_EDITS),
        ('MarkFailSegmentR', 'MarkFailSegmentP', 'def', _SEG_EDITS),
        ('ILiftsR', 'ILiftsP', 'eqns', {}),
        ('IEnvStepsR', 'IEnvStepsP', 'eqns', {}),
        ('ILiftTraceR', 'ILiftTraceP', 'inductive', {}),
        ('IRestartsR', 'IRestartsP', 'eqns', {}),
    ]
] + [
    # IRUN-BUILD-1: the lift's conditions and the restarts with a shared
    # protected object read (LeanObjectModel/CallLiftLe.lean): `LiftAt`'s
    # `protect` at `rc ≤ 0`, and `IRestartsR` asking `LiftAtLe` for `LiftAt`.
    dict(copy='LiftAtLe', file='LeanObjectModel/CallLiftLe.lean', legacy='LiftAt', kind='structure',
         legacy_file='LeanObjectModel/CallLiftI.lean', renames=[('LiftAtLe', 'LiftAt')],
         edits={'protect': [('o.1.rc = 0', 'o.1.rc ≤ 0')]}, drops=[], additions=[]),
    dict(copy='IRestartsRLe', file='LeanObjectModel/CallLiftLe.lean', legacy='IRestartsR', kind='eqns',
         legacy_file='LeanObjectModel/RelyBacked.lean', renames=[('IRestartsRLe', 'IRestartsR')],
         edits={'<body>': [("→ LiftAt Q₀ hf G σ' (s.withView V rd))", "→ LiftAtLe Q₀ hf G σ' (s.withView V rd))"),
                           ('→ LiftAt Q₀ hf G τ (s.withView V rd))', '→ LiftAtLe Q₀ hf G τ (s.withView V rd))'),
                           ('→ LiftAt Q₀ hf G (σ.liftIn [] t σ.g.raw σ.g.resv) t)',
                            '→ LiftAtLe Q₀ hf G (σ.liftIn [] t σ.g.raw σ.g.resv) t)')]},
         drops=[], additions=[]),
    # OP3-5-TEMP: TempRunS's labelled arms as one-edge labels. Each arm's
    # premises between its own witness and its result are TempRunS's
    # verbatim; the binders and recursive premise, the own witness
    # (`GRunS.seqOwn` at the live index for `cw = ⊥`) and the result (the
    # accounting `TempPh` and the edge's events for the run's indices) are
    # the declared edits.
    dict(copy='AtomicTempLabel', file='LeanObjectModel/TempRunOn.lean', legacy='TempRunS',
         kind='inductive', legacy_file='LeanObjectModel/TempRunS.lean', renames=[],
         edits={'<header>': [None], 'incImm': [None], 'incCheck': [None], 'incLand': [None],
                'incStale': [None], 'dec': [None], 'store': [None], 'retire': [None],
                'dropStored': [None]},
         drops=['done', 'own', 'env'], additions=[]),
]


def strip_comments(text):
    """Blank out comments (nested block comments, docstrings, line
    comments) and the contents of string literals, keeping line structure
    outside strings; `find_decl` refuses a copied declaration holding a `"`."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2; continue
            if text.startswith('-/', i):
                depth -= 1; i += 2; continue
            out.append('\n' if text[i] == '\n' else ' '); i += 1; continue
        if text.startswith('/-', i):
            depth = 1; i += 2; out.append('  '); continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append('"' + ' ' * (j - i - 1) + '"'); i = j + 1; continue
        out.append(text[i]); i += 1
    if depth:
        raise ValueError('unterminated comment')
    return ''.join(out)


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def pin(s):
    return hashlib.sha256(s.encode()).hexdigest()[:16]


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*"
                  r"(inductive|structure|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.M)
FIELD = re.compile(r"^  ([A-Za-z_][A-Za-z0-9_'!?]*)\s*(?=[:({\[⦃])", re.M)
ARM = re.compile(r"^  \| ([A-Za-z_][A-Za-z0-9_'!?]*)", re.M)


# the commands that can follow a copied declaration at column 0 (comments are
# blanked first); anything else at column 0 continues the declaration
NEXT_CMD = re.compile(
    r"(theorem|def|abbrev|structure|inductive|class|instance|example|"
    r"attribute|public|private|protected|noncomputable|section|namespace|end|"
    r"variable|open|set_option|universe|mutual|macro|syntax|local|scoped|unsafe|"
    r"partial|opaque|axiom|initialize|builtin_initialize|notation|"
    r"infix|infixl|infixr|prefix|postfix|elab|macro_rules|export|omit|include|"
    r"deriving\s+(noncomputable\s+)?instance)(?=[\s:]|$)"
    r"|@\[|#[A-Za-z_]+(?=[\s:]|$)")


def find_decl(text, name, kind):
    """The declaration `name` of `kind` in `text` (comments blanked):
    from its keyword to the next line at column 0 that is not blank."""
    found = [m for m in DECL.finditer(text) if m.group(2) == name]
    if len(found) != 1:
        raise ValueError(f'{name}: {len(found)} declarations found, expected 1')
    m = found[0]
    if m.group(1) != ('def' if kind == 'eqns' else kind):
        raise ValueError(f'{name}: a {m.group(1)}, expected a {kind}')
    start = m.start()
    end = len(text)
    for nl in re.finditer(r'\n(?=\S)', text[m.end():]):
        end = m.end() + nl.start() + 1
        break
    # the line ending the declaration must start a new command: anything else at
    # column 0 (`where`, `termination_by`, `decreasing_by`, `inductive_fixpoint`,
    # a constructor `|`, ...) continues it, would not be compared, and is refused
    nxt = text[end:].split('\n', 1)[0]
    if end < len(text) and not NEXT_CMD.match(nxt):
        raise ValueError(f'{name}: the line after it at column 0 does not start a known '
                         f'command (a continuation, not compared): `{nxt.strip()[:60]}`; '
                         f'if it is a new command, add its keyword to NEXT_CMD')
    # string literals are blanked (their contents not compared), and a char
    # literal `'"'` would open one hiding the code after it: refuse both
    if '"' in text[start:end]:
        raise ValueError(f'{name}: a string or char literal (`"`), whose contents '
                         f'would not be compared')
    return text[start:end]


def parts_of(decl, kind, name):
    """The header and the named parts, in order. A definition by equations
    (`eqns`) has its header, up to its first equation, and its equations,
    in order, as one part `<body>`."""
    if kind == 'eqns':
        m = re.search(r'\n  \| ', decl)
        if not m:
            raise ValueError(f'{name}: no equations')
        if re.search(r':=\s*$', decl[:m.start()]):
            raise ValueError(f'{name}: a `:=` before the equations')
        # the column of each line starting with `|` is kept (`⟦n⟧`): Lean
        # attaches an alternative by its column, which `norm` would erase
        body = re.sub(r'\n( *)(?=\|)', lambda c: f'\n⟦{len(c.group(1))}⟧', decl[m.start():])
        return norm(decl[:m.start()]), [('<body>', norm(body))]
    if kind == 'def':
        i = decl.find(':=')
        if i < 0:
            raise ValueError(f'{name}: no `:=`')
        return norm(decl[:i]), [('<body>', norm(decl[i + 2:]))]
    if kind == 'inductive':
        ms = list(ARM.finditer(decl))
        if not ms:
            raise ValueError(f'{name}: no constructors')
        # every line at indent 2 must start a constructor
        for line in decl.split('\n')[1:]:
            if re.match(r'^  \S', line) and not line.startswith('  | '):
                raise ValueError(f'{name}: unrecognized line at indent 2: {line.strip()[:60]}')
    else:
        w = re.search(r'\bwhere\b', decl)
        if not w:
            raise ValueError(f'{name}: no `where`')
        body = decl[w.end():]
        for line in body.split('\n')[1:]:
            if re.match(r'^  \S', line) and not FIELD.match(line):
                raise ValueError(f'{name}: unrecognized line at indent 2: {line.strip()[:60]}')
        ms = [m for m in FIELD.finditer(decl) if m.start() > w.start()]
        if not ms:
            raise ValueError(f'{name}: no fields')
    header = norm(decl[:ms[0].start()])
    parts = []
    for k, m in enumerate(ms):
        e = ms[k + 1].start() if k + 1 < len(ms) else len(decl)
        parts.append((m.group(1), norm(decl[m.start():e])))
    names = [p for p, _ in parts]
    dup = {p for p in names if names.count(p) > 1}
    if dup:
        raise ValueError(f'{name}: repeated parts {sorted(dup)}')
    return header, parts


def load(root, rel, name, kind, cache):
    if rel not in cache:
        with open(os.path.join(root, rel), encoding='utf-8', newline='') as f:
            cache[rel] = strip_comments(f.read())
    return parts_of(find_decl(cache[rel], name, kind), kind, name)


def apply_edits(text, edits, where):
    for old, new in edits:
        c = text.count(old)
        if c != 1:
            raise ValueError(f'{where}: the edit `{old[:50]}` applies {c} times, expected once')
        text = text.replace(old, new)
    return text


def rename(text, renames):
    for a, b in renames:
        text = re.sub(r"(?<![\w.'])" + re.escape(a) + r"(?![\w'])", b, text)
    return text


def load_pins(root):
    path = os.path.join(root, 'scripts', 'check_copies.pins')
    pins = {}
    with open(path, encoding='utf-8') as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            key, h = line.split()
            pins[key] = h
    return pins


def trust_rows(root):
    """docs/TRUST.md's *Copied relations* table: (copy, part, change)."""
    with open(os.path.join(root, 'docs', 'TRUST.md'), encoding='utf-8') as f:
        text = f.read()
    m = re.search(r'^#+ Copied relations\b.*?$(.*?)(?=^#+ |\Z)', text, re.M | re.S)
    if not m:
        raise ValueError('docs/TRUST.md: no *Copied relations* section')
    rows = set()
    for line in m.group(1).split('\n'):
        cells = [c.strip() for c in line.strip().strip('|').split('|')] if line.startswith('|') else []
        if len(cells) >= 3 and cells[0].startswith('`') and cells[1].startswith('`'):
            rows.add((cells[0].strip('`'), cells[1].strip('`'), cells[2].split()[0].strip('*:')))
    return rows


def check(root, show=None):
    problems, report, cache = [], [], {}
    try:
        pins = load_pins(root)
    except (OSError, ValueError) as e:
        return [f'pins: {e}'], []
    seen_pins = set()
    want_rows = set()
    for sp in SPEC:
        cp, lg = sp['copy'], sp['legacy']
        try:
            lh, lparts = load(root, sp.get('legacy_file', LEGACY), lg, sp['kind'], cache)
            ch, cparts = load(root, sp['file'], cp, sp['kind'], cache)
            if 'param' in sp:
                if ch.count(sp['param']) != 1:
                    raise ValueError(f'{cp}: the parameter `{sp["param"]}` appears '
                                     f'{ch.count(sp["param"])} times in its header, expected once')
                # the binder's place is fixed: right after the frame's `hf`
                if norm('(hf : Nat → Nat) ' + sp['param']) not in ch:
                    raise ValueError(f'{cp}: the parameter `{sp["param"]}` is not right after '
                                     f'`(hf : Nat → Nat)`')
                ch = norm(ch.replace(sp['param'], ''))
            # the renames must be one to one: a copy naming a rename's target
            # itself (`OtherStepP A Ψ Q P hf` where it should say `R`, or `Prim`
            # in a constructor of `PrimX`) would be compared as if it said the
            # rename's source
            for a, b in sp['renames']:
                for p, t in [('<header>', ch)] + cparts:
                    if re.search(r"(?<![\w.'])" + re.escape(b) + r"(?![\w'])", t):
                        raise ValueError(f'{cp}.{p}: names `{b}`, which its rename of `{a}` '
                                         f'stands for; write `{a}`')
        except (OSError, ValueError) as e:
            problems.append(str(e)); continue
        if show in (cp, lg):
            for nm, (h, ps) in ((lg, (lh, lparts)), (cp, (ch, cparts))):
                print(f'== {nm} <header> {pin(h)}\n   {h}')
                for p, t in ps:
                    print(f'-- {p} {pin(t)}\n   {t}')
        # the pins: every legacy part and the header
        for p, t in [('<header>', lh)] + lparts:
            key = f'{lg}.{p}'
            seen_pins.add(key)
            if key not in pins:
                problems.append(f'{key}: no pin (scripts/check_copies.pins)')
            elif pins[key] != pin(t):
                problems.append(f'{key}: changed on main (pin {pins[key]}, now {pin(t)}); '
                                f'review {cp} against it and update the pin')
        ed = sp['edits']
        lnames = [p for p, _ in lparts]
        for p in list(ed) + sp['drops']:
            if p not in lnames + ['<header>']:
                problems.append(f'{cp}: an edit or drop of `{p}`, which {lg} does not have')
        # the copy's parts, in order: the kept legacy ones, then the additions
        kept = [p for p in lnames if p not in sp['drops']]
        cnames = [p for p, _ in cparts]
        if [p for p in cnames if p not in sp['additions']] != kept or \
                sorted(p for p in cnames if p in sp['additions']) != sorted(sp['additions']):
            problems.append(f'{cp}: parts {cnames}; expected {lg}\'s {kept} in this order, '
                            f'and the additions {sp["additions"]}')
        cmap = dict(cparts)
        lmap = dict(lparts)
        for p in ['<header>'] + kept:
            ltext = lh if p == '<header>' else lmap[p]
            ctext = ch if p == '<header>' else cmap.get(p)
            if ctext is None:
                continue
            edits = ed.get(p, [])
            try:
                if edits == [None]:
                    edits = EDITS_LONG[(cp, p)]
                want = apply_edits(ltext, edits, f'{cp}.{p}')
            except (KeyError, ValueError) as e:
                problems.append(str(e)); continue
            got = rename(ctext, sp['renames'])
            if got != want:
                i = next((k for k in range(min(len(got), len(want))) if got[k] != want[k]),
                         min(len(got), len(want)))
                problems.append(f'{cp}.{p}: differs from {lg}.{p} beyond its declared edits, at '
                                f'`…{want[max(0, i - 30):i + 40]}…` (expected) vs '
                                f'`…{got[max(0, i - 30):i + 40]}…` (the copy)')
        for p in ed:
            want_rows.add((cp, p, 'edit'))
        if 'param' in sp:
            want_rows.add((cp, '<header>', 'edit'))
        for p in sp['drops']:
            want_rows.add((cp, p, 'drop'))
        for p in sp['additions']:
            want_rows.add((cp, p, 'new'))
        report.append(f'{cp}: {len(kept)} parts of {lg} ({len(kept) - len([p for p in ed if p != "<header>"])} '
                      f'literal, {len([p for p in ed if p != "<header>"])} edited), '
                      f'{len(sp["drops"])} dropped, {len(sp["additions"])} new')
    for key in sorted(set(pins) - seen_pins):
        problems.append(f'{key}: a pin of no legacy part')
    try:
        rows = trust_rows(root)
        for r in sorted(want_rows - rows):
            problems.append(f'docs/TRUST.md, *Copied relations*: no row for {r[0]}.{r[1]} ({r[2]})')
        for r in sorted(rows - want_rows):
            problems.append(f'docs/TRUST.md, *Copied relations*: the row {r[0]}.{r[1]} ({r[2]}) '
                            f'is no declared difference')
    except (OSError, ValueError) as e:
        problems.append(str(e))
    return problems, report


# Edits too long to read inline in SPEC.
_SHARED = '(∀ o, s.V.heap a = some o → o.1.rc = 1 ∨ ∀ x ∈ o.2.elems, ¬ s.SharedLive x) →'
EDITS_LONG = {
    ('AtomicTempLabel', '<header>'): [('inductive TempRunS (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (a : Nat) (s₀ : RunState) (S₀ : List Nat) (n₀ : Nat) (k₀ : Bool) : List RunStep → List TempEv → List Nat → Nat → Bool → RunState → Prop',
        'inductive AtomicTempLabel (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (tid : Nat) (hf : Nat → Nat) (a : Nat) {Wr : Type} : List Nat → (Nat → Nat) → (Nat → Nat) → RunState → RunState → TempPh Wr → TempPh Wr → List TempEv → Prop')],
    ('AtomicTempLabel', 'incImm'): [("| incImm {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} {o : Obj} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| incImm {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr} {o : Obj} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) (log ++ [TempEv.ofInc o.1.rc]) S (n + 1) false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n + 1, S, false, wr⟩ [TempEv.ofInc o.1.rc]")],
    ('AtomicTempLabel', 'incCheck'): [("| incCheck {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| incCheck {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log S n true s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n, S, true, wr⟩ []")],
    ('AtomicTempLabel', 'incLand'): [("| incLand {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n true s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| incLand {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) (log ++ [.inc false]) S (n + 1) false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, true, wr⟩ ⟨n + 1, S, false, wr⟩ [.inc false]")],
    ('AtomicTempLabel', 'incStale'): [("| incStale {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| incStale {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) (log ++ [.inc true]) S (n + 1) false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n + 1, S, false, wr⟩ [.inc true]")],
    ('AtomicTempLabel', 'dec'): [("| dec {tr : List RunStep} {log : List TempEv} {S : List Nat} {n : Nat} {s s' : RunState} {c p : Nat → Nat} {o : Obj} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S (n + 1) false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| dec {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n : Nat} {S : List Nat} {wr : Wr} {o : Obj} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) (log ++ [.dec o.1.rc]) S n false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n + 1, S, false, wr⟩ ⟨n, S, false, wr⟩ [.dec o.1.rc]")],
    ('AtomicTempLabel', 'store'): [("| store {tr : List RunStep} {log : List TempEv} {S : List Nat} {n k q : Nat} {s s' : RunState} {c p : Nat → Nat} {o' : Obj} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S (n + k) false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| store {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n k q : Nat} {S : List Nat} {wr : Wr} {o' : Obj} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log (q :: S) n false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n + k, S, false, wr⟩ ⟨n, q :: S, false, wr⟩ []")],
    ('AtomicTempLabel', 'retire'): [("| retire {tr : List RunStep} {log : List TempEv} {S : List Nat} {n q : Nat} {s s' : RunState} {c p : Nat → Nat} {o : Obj} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| retire {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n q : Nat} {S : List Nat} {wr : Wr} {o : Obj} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) log (S.erase q) (n + o.2.refs.count a) false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n + o.2.refs.count a, S.erase q, false, wr⟩ []")],
    ('AtomicTempLabel', 'dropStored'): [("| dropStored {tr : List RunStep} {log : List TempEv} {S : List Nat} {n q : Nat} {s s' : RunState} {c p : Nat → Nat} {o oa : Obj} : TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ tr log S n false s → OwnStepS A Ψ Q₀ Q tid (fun _ => False) hf c p s s' → ",
        "| dropStored {W : List Nat} {c p : Nat → Nat} {s s' : RunState} {n q : Nat} {S : List Nat} {wr : Wr} {o oa : Obj} : GRunS.seqOwn A Ψ Q₀ Q tid hf W () c p s s' () → "),
        ("→ TempRunS A Ψ Q₀ Q P tid hf a s₀ S₀ n₀ k₀ (tr ++ [⟨true, c, p, s'⟩]) (log ++ (decLog oa.1.rc (o.2.refs.count a)).map fun e => .dec e.2) (S.erase q) n false s'",
        "→ AtomicTempLabel A Ψ Q₀ Q tid hf a W c p s s' ⟨n, S, false, wr⟩ ⟨n, S.erase q, false, wr⟩ ((decLog oa.1.rc (o.2.refs.count a)).map fun e => .dec e.2)")],
    ('PrimX', 'copyArray'): [('CopyArrayPreGlobal A s.held own s.L s.D a expand s.V s.rd →',
                              'CopyArrayPreGlobal A s.held own s.L s.D a expand s.V s.rd → ' + _SHARED)],
    ('PrimX', 'arrayEnsure'): [('ArrayEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd →',
                                'ArrayEnsureExclusivePreGlobal A s.held own s.L s.D a s.V s.rd → ' + _SHARED)],
    ('PendStepX', 'getInc'): [('(.skippedInc w)) →',
                               '(.skippedInc w) ∧ ¬ (Layout.rcSticky < o.1.rc ∧ o.1.rc < 0)) →')],
}


def write_pins(root):
    """Record the current legacy pins (after a reviewed change on main).
    Refuses while any copy fails against the current legacy text: a pin
    records a reviewed legacy text, not a way past the comparison."""
    probs, _ = check(root)
    other = [q for q in probs if 'changed on main' not in q and 'no pin' not in q
             and 'a pin of no legacy part' not in q]
    if other:
        raise ValueError('refusing to write pins while the copies fail:\n' + '\n'.join(other))
    cache, lines = {}, ['# SHA-256 (first 16 hex digits) of each legacy part copied by an',
                        '# OPSPLIT 3 or ASSUMED-BACKING relation, normalized (scripts/check_copies.py).',
                        '# Regenerate with `--write-pins` only after reviewing the copy.']
    for sp in SPEC:
        lh, lparts = load(root, sp.get('legacy_file', LEGACY), sp['legacy'], sp['kind'], cache)
        for p, t in [('<header>', lh)] + lparts:
            lines.append(f'{sp["legacy"]}.{p} {pin(t)}')
    with open(os.path.join(root, 'scripts', 'check_copies.pins'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')


_CL = 'LeanObjectModel/CallLiftI.lean'
_RB = 'LeanObjectModel/RelyBacked.lean'


def self_test(root):
    """Each mutation of a scratch copy of the relevant files must be rejected."""
    files = sorted({LEGACY, 'docs/TRUST.md', 'scripts/check_copies.pins'} | {sp['file'] for sp in SPEC} |
                   {sp.get('legacy_file', LEGACY) for sp in SPEC})
    base, _ = check(root)
    if base:
        print('self-test: the tree itself fails:'); print('\n'.join(base)); return 1

    def sub(rel, old, new, count=1):
        """Replace the first `count` matches of `old` in `rel`, any run of
        whitespace in `old` matching any run in the file."""
        pat = re.compile(r'\s+'.join(re.escape(w) for w in old.split()))
        lead = old[:len(old) - len(old.lstrip())]
        if new.startswith(lead):
            new = new[len(lead):]

        def f(d):
            p = os.path.join(d, rel)
            with open(p, encoding='utf-8', newline='') as fh:
                t = fh.read()
            if not pat.search(t):
                raise RuntimeError(f'mutation text not found in {rel}: {old[:60]}')
            with open(p, 'w', encoding='utf-8', newline='') as fh:
                fh.write(pat.sub(lambda m: new, t, count))
        return f

    def swap_prim(d):
        p = os.path.join(d, 'LeanObjectModel/EnvStepX.lean')
        with open(p, encoding='utf-8', newline='') as fh:
            t = fh.read()
        i = t.index('\ninductive PrimX ')
        a = t.index('\n  | incRefN ', i); b = t.index('\n  | decRefLive ', a); c = t.index('\n  | decRef ', b)
        with open(p, 'w', encoding='utf-8', newline='') as fh:
            fh.write(t[:a] + t[b:c] + t[a:b] + t[c:])

    def repin_after(mut):
        """`mut`, then the pins rewritten as `--write-pins` would, bypassing
        its refusal: the comparison alone must still reject the copy."""
        def f(d):
            mut(d)
            cache, lines = {}, []
            for sp in SPEC:
                lh, lparts = load(d, sp.get('legacy_file', LEGACY), sp['legacy'], sp['kind'], cache)
                for p, t in [('<header>', lh)] + lparts:
                    lines.append(f'{sp["legacy"]}.{p} {pin(t)}')
            with open(os.path.join(d, 'scripts', 'check_copies.pins'), 'w', encoding='utf-8') as fh:
                fh.write('\n'.join(lines) + '\n')
        return f

    mutations = [
        ('the #179 drift of OwnStepS.update re-created', 'OwnStepS.update: differs',
         sub('LeanObjectModel/OwnStepS.lean',
             '(∃ size w, (o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧ 0 < hf y) ∨\n'
             '        (∃ size w, o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧\n'
             '          ∃ z, z ≠ y ∧ CallAccessible hf s z ∧ s.g.OwnsEdge z y)',
             '∃ size w, (o.2 = .sealed .ref size w ∨ o.2 = .sealed .thunk size w) ∧ 0 < hf y)')),
        ('a change on main to an edited arm (Prim.incRefN)', 'Prim.incRefN: changed on main',
         sub(LEGACY, 'CountWordAt A s.V s.rd a → IncCountApart s.V a → n < 2 ^ 64 →',
             'CountWordAt A s.V s.rd a → IncCountApart s.V a → n < 2 ^ 63 →')),
        ('a change on main to a dropped arm (PendStep.staleAbort)', 'PendStep.staleAbort: changed on main',
         sub(LEGACY, '  | staleAbort {s s\' : GState} {t a : Nat} :', '  | staleAbort {s s\' : GState} {a t : Nat} :')),
        ('a change on main to a literal arm (PendStep.begin)', 'PendStep.begin: changed on main',
         sub(LEGACY, '      1 ≤ n → n ≤ Layout.rcIncMax → l.OK s a → a ∉ s.D → s.V.heap a = some o →',
             '      1 ≤ n → n < Layout.rcIncMax → l.OK s a → a ∉ s.D → s.V.heap a = some o →')),
        ('an underscore field renamed in the copy (OtherStepT.pend_eq)', 'OtherStepT: parts',
         sub('LeanObjectModel/OtherStepT.lean', '  pend_eq :', '  pend_eq\' :')),
        ('an underscore field changed in the copy (OtherStepT.mine_eq)', 'OtherStepT.mine_eq: differs',
         sub('LeanObjectModel/OtherStepT.lean', '  mine_eq : s\'.mine = s.mine', '  mine_eq : s.mine = s\'.mine')),
        ('the copy\'s instance binder dropped (OwnStepS, [DecidablePred cw])', 'OwnStepS.<header>: differs',
         sub('LeanObjectModel/OwnStepS.lean', '    [DecidablePred cw] (hf c p : Nat → Nat) : RunState → RunState → Prop',
             '    (hf c p : Nat → Nat) : RunState → RunState → Prop')),
        ('the copy\'s instance binder changed (OwnStepS, [DecidablePred cw])', 'OwnStepS.<header>: differs',
         sub('LeanObjectModel/OwnStepS.lean', '    [DecidablePred cw] (hf c p : Nat → Nat) : RunState → RunState → Prop',
             '    [DecidableEq Nat] (hf c p : Nat → Nat) : RunState → RunState → Prop')),
        ('an extra premise in a literal copy (PendStepX.finish)', 'PendStepX.finish: differs',
         sub('LeanObjectModel/EnvStepX.lean', '      .writer w ∈ s.pend → w.cursor = w.size → w.out = [] →',
             '      .writer w ∈ s.pend → w.cursor = w.size → w.out = [] → True →')),
        ('a dropped arm restored in the copy (PendStepX.staleAbort)', 'PendStepX: parts',
         sub('LeanObjectModel/EnvStepX.lean', '  | getOpen {s s\' : GState} {x w : Nat}',
             '  | staleAbort {s s\' : GState} : PendStepX A (fun _ => 0) (fun _ => 0) s s\'\n'
             '  | getOpen {s s\' : GState} {x w : Nat}')),
        ('a copied arm renamed (PrimX.decRefLive)', 'PrimX: parts',
         sub('LeanObjectModel/EnvStepX.lean', '  | decRefLive ', '  | decRefLive_ ')),
        ('two copied arms swapped (PrimX.decRefLive, incRefN)', 'PrimX: parts', swap_prim),
        ('a change on main to a literal arm, re-pinned, the copy not followed (PendStep.begin)',
         'PendStepX.begin: differs', repin_after(sub(LEGACY,
             '      1 ≤ n → n ≤ Layout.rcIncMax → l.OK s a → a ∉ s.D → s.V.heap a = some o →',
             '      1 ≤ n → n < Layout.rcIncMax → l.OK s a → a ∉ s.D → s.V.heap a = some o →'))),
        ('a change on main inside an edited arm\'s edit, re-pinned (Prim.incRefN)',
         'PrimX.incRefN: the edit', repin_after(sub(LEGACY,
             'CountWordAt A s.V s.rd a → IncCountApart s.V a → n < 2 ^ 64 →',
             'CountWordAt A s.V s.rd a → IncCountApart s.V a → n < 2 ^ 63 →'))),
        ('a stale TRUST row', 'is no declared difference', sub('docs/TRUST.md', '| `PendStepX` | `staleAbort` |', '| `PendStepX` | `staleAbortX` |')),
        ('a pin edited', 'OwnStepM.update: no pin', sub('scripts/check_copies.pins', 'OwnStepM.update ', 'OwnStepM.update0 ')),
        ('a change on main to an equation (ILiftsP, its env clause)', 'ILiftsP.<body>: changed on main',
         sub(_CL, '  | σ, s, .env V rd :: evs => ∀ c p σ\', OtherStepP A Ψ Q P hf c p σ σ\' → σ\'.g.V = V → σ\'.g.rd = rd →\n'
             '      DisciplineP Q P hf σ\' → σ\'.Laid A hf → σ\'.g.TokensOK →\n        ILiftsP',
             '  | σ, s, .env V rd :: evs => ∀ c p σ\', OtherStepP A Ψ Q P hf c p σ σ\' → σ\'.g.V = V → σ\'.g.rd = rd →\n'
             '      DisciplineP Q P hf σ\' → σ\'.Laid A hf →\n        ILiftsP')),
        ('a change on main to an equation, re-pinned, the copy not followed (IRestartsP)',
         'IRestartsR.<body>: differs', repin_after(sub(_CL,
             '  | σ, s, .mark w reqs V rd :: evs => MarkDom Q₀ σ.g.V.heap w ∧',
             '  | σ, s, .mark w reqs V rd :: evs => σ.g.CallIdle ∧ MarkDom Q₀ σ.g.V.heap w ∧'))),
        ('a change on main to a segment, re-pinned (MarkSegmentP)', 'MarkSegmentR.<body>: differs',
         repin_after(sub(_CL, '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)',
                         '        ∀ r ∈ s₁.g.marks, r.reqs = reqs)'))),
        ('the rely hard-coded in a copied equation (IEnvStepsR, its env step)', 'IEnvStepsR.<body>: names',
         sub(_RB, '  | σ, s, .env V rd :: evs => ∃ c p σ\', R c p σ σ\' ∧',
             '  | σ, s, .env V rd :: evs => ∃ c p σ\', OtherStepP A Ψ Q P hf c p σ σ\' ∧')),
        ('a drift of a copied arm (ILiftTraceR.env)', 'ILiftTraceR.env: differs',
         sub(_RB, '      R c p σ σ\' → σ\'.g.V = V → σ\'.g.rd = rd →\n      ILiftTraceR',
             '      R c p σ σ\' → σ\'.g.V = V →\n      ILiftTraceR')),
        ('the rely parameter dropped (ILiftsR)', 'ILiftsR: the parameter',
         sub(_RB, 'def ILiftsR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat) (R : RelyStep)',
             'def ILiftsR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q P : Nat → Prop) (hf : Nat → Nat)')),
        ('the rely parameter moved before the frame (MarkFailSegmentR)',
         'MarkFailSegmentR: the parameter `(R : RelyStep)` is not right after',
         sub(_RB, 'def MarkFailSegmentR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (hf : Nat → Nat) (R : RelyStep) (w : Nat)',
             'def MarkFailSegmentR (A : AddrProfile) (Ψ : RetPolicy) (Q₀ Q : Nat → Prop) (R : RelyStep) (hf : Nat → Nat) (w : Nat)')),
        ('a suffix at column 0 after a copy by equations (IEnvStepsR)',
         'IEnvStepsR: the line after it at column 0 does not start a known command',
         sub(_RB, '        IEnvStepsR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs\n',
             '        IEnvStepsR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs\ntermination_by σ s evs => evs.length\n')),
        ('an `inductive_fixpoint` at column 0 after a copy by equations (IEnvStepsR)',
         'IEnvStepsR: the line after it at column 0 does not start a known command',
         sub(_RB, '        IEnvStepsR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs\n',
             '        IEnvStepsR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs\ninductive_fixpoint\n')),
        ('a constructor at column 0 after a copied inductive (ILiftTraceR)',
         'ILiftTraceR: the line after it at column 0 does not start a known command',
         sub(_RB, '      OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o\' →\n'
                  '      (∃ size v v\', o.2 = .sealed .ref size [v] ∧ o\'.2 = .sealed .ref size [v\'] ∧ k.Words v v\') →\n'
                  '      ILiftTraceR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ →\n'
                  '      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.refSwap k x t :: evs) τ\n',
             '      OwnRefUpd A Ψ Q₀ Q hf c p σ (σ.liftIn [] t σ.g.raw σ.g.resv) x o o\' →\n'
             '      (∃ size v v\', o.2 = .sealed .ref size [v] ∧ o\'.2 = .sealed .ref size [v\'] ∧ k.Words v v\') →\n'
             '      ILiftTraceR A Ψ Q₀ Q P hf R (σ.liftIn [] t σ.g.raw σ.g.resv) t evs τ →\n'
             '      ILiftTraceR A Ψ Q₀ Q P hf R σ s (.refSwap k x t :: evs) τ\n'
             '| extra (σ : RunState) (s : CallState) : ILiftTraceR A Ψ Q₀ Q P hf R σ s [] σ\n')),
        ('a `deriving` clause at column 0 after a copied definition (MarkSegmentR)',
         'MarkSegmentR: the line after it at column 0 does not start a known command',
         sub(_RB, '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\n',
             '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\nderiving Nonempty\n')),
        ('a `deriving` clause at column 0 naming a class with a letter-like character (MarkSegmentR)',
         'MarkSegmentR: the line after it at column 0 does not start a known command',
         sub(_RB, '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\n',
             '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\nderiving instance℘\n')),
        ('an array literal at column 0 after a copied definition (MarkSegmentR)',
         'MarkSegmentR: the line after it at column 0 does not start a known command',
         sub(_RB, '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\n',
             '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\n#[]\n')),
        ('a string literal in a copy (MarkSegmentR)', 'MarkSegmentR: a string or char literal',
         sub(_RB, '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\n',
             '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs ∧ "a" = "a")\n')),
        ('a char literal opening a fake string in a copy (MarkSegmentR)', 'MarkSegmentR: a string or char literal',
         sub(_RB, '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs)\n',
             '        ∀ r ∈ s₁.g.marks, r.byCall = true → r.reqs = reqs ∧ \'"\' = \'"\')\n')),
        ('an equation re-indented (IRestartsR)', 'IRestartsR.<body>: differs',
         sub(_RB, '  | σ, s, .env V rd :: evs => ∀ c p σ\', R c p σ σ\' → σ\'.g.V = V → σ\'.g.rd = rd →\n'
                  '      DisciplineP Q P hf σ\' → σ\'.Laid A hf → σ\'.g.TokensOK → σ\'.At (s.withView V rd) →',
             '    | σ, s, .env V rd :: evs => ∀ c p σ\', R c p σ σ\' → σ\'.g.V = V → σ\'.g.rd = rd →\n'
                  '      DisciplineP Q P hf σ\' → σ\'.Laid A hf → σ\'.g.TokensOK → σ\'.At (s.withView V rd) →')),
        ('a stale TRUST row of a rely copy', 'no row for ILiftsR.<header>',
         sub('docs/TRUST.md', '| `ILiftsR` | `<header>` |', '| `ILiftsRX` | `<header>` |')),
        ('a copy naming its legacy relation, no parameter (PrimX, a constructor\'s result)',
         'PrimX.incRefN: names `Prim`',
         sub('LeanObjectModel/EnvStepX.lean', "      PrimX A (fun _ => 0) (fun q => if q = a then n else 0) s V' rd'",
             "      Prim A (fun _ => 0) (fun q => if q = a then n else 0) s V' rd'")),
        ('a recursive call reverted to the legacy relation (IRestartsRLe, its env clause)',
         'IRestartsRLe.<body>: names `IRestartsR`',
         sub('LeanObjectModel/CallLiftLe.lean', "          IRestartsRLe A Ψ Q₀ Q P hf R G Fin σ' (s.withView V rd) evs",
             "          IRestartsR A Ψ Q₀ Q P hf R G Fin σ' (s.withView V rd) evs")),
        ('the relaxed protect reverted (LiftAtLe)', 'LiftAtLe.protect: differs',
         sub('LeanObjectModel/CallLiftLe.lean', '  protect : ∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc ≤ 0',
             '  protect : ∀ c, s.Reads G c → Q c → ∀ o, s.view.heap c = some o → o.1.rc = 0')),
    ]
    # changes that are not meaning: accepted
    controls = [
        ('a copied arm rewrapped (PendStepX.finish)',
         sub('LeanObjectModel/EnvStepX.lean', '      .writer w ∈ s.pend → w.cursor = w.size → w.out = [] →',
             '      .writer w ∈ s.pend → w.cursor = w.size →\n        w.out = [] →')),
        ('a legacy docstring changed (OtherStepP.notPending)',
         sub(LEGACY, 'None whose increment is pending, nor any an operation in flight parks after it',
             'None whose increment is pending, nor any that an operation in flight parks after it')),
        ('a comment in a copy (PrimX.scratch)',
         sub('LeanObjectModel/EnvStepX.lean', '  | scratch ', '  -- a comment\n  | scratch ')),
        ('a copied equation rewrapped (IRestartsR)',
         sub(_RB, '  | σ, s, .mark w reqs V rd :: evs => MarkDom Q₀ σ.g.V.heap w ∧',
             '  | σ, s, .mark w reqs V rd :: evs =>\n      MarkDom Q₀ σ.g.V.heap w ∧')),
    ]
    failed = 0
    for desc, mut in controls:
        d = tempfile.mkdtemp(prefix='check-copies-', dir=os.environ.get('TMPDIR', '/var/tmp'))
        try:
            for rel in files:
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                shutil.copyfile(os.path.join(root, rel), os.path.join(d, rel))
            mut(d)
            probs, _ = check(d)
        except RuntimeError as e:
            print(f'self-test: {e}'); failed += 1; continue
        finally:
            shutil.rmtree(d)
        if probs:
            print(f'self-test: REJECTED a control: {desc}: {probs[0][:140]}'); failed += 1
        else:
            print(f'self-test: accepted: {desc}')
    for desc, want, mut in mutations:
        d = tempfile.mkdtemp(prefix='check-copies-', dir=os.environ.get('TMPDIR', '/var/tmp'))
        try:
            for rel in files:
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                shutil.copyfile(os.path.join(root, rel), os.path.join(d, rel))
            mut(d)
            probs, _ = check(d)
        except RuntimeError as e:
            print(f'self-test: {e}'); failed += 1; continue
        finally:
            shutil.rmtree(d)
        hit = [q for q in probs if want in q]
        if hit:
            print(f'self-test: rejected: {desc}: {hit[0][:140]}')
        elif probs:
            print(f'self-test: rejected for another reason: {desc}: {probs[0][:140]}'); failed += 1
        else:
            print(f'self-test: ACCEPTED: {desc}'); failed += 1
    # `--write-pins` refuses while a copy fails
    d = tempfile.mkdtemp(prefix='check-copies-', dir=os.environ.get('TMPDIR', '/var/tmp'))
    try:
        for rel in files:
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            shutil.copyfile(os.path.join(root, rel), os.path.join(d, rel))
        mutations[0][2](d)
        try:
            write_pins(d)
            print('self-test: --write-pins ACCEPTED a drifted copy'); failed += 1
        except ValueError:
            print('self-test: --write-pins refuses a drifted copy')
    finally:
        shutil.rmtree(d)
    if failed:
        return 1
    print(f'self-test: check_copies rejects each of {len(mutations)} mutations, each for its reason, '
          f'and accepts {len(controls)} changes of form; --write-pins refuses a drifted copy')
    return 0


# ---------------------------------------------------------------------------
# BIGNAT-VERIF-PORT: verbatim copies of lean4's BigNat value proofs.
#
# verif/LeanObjectModelVerif/Init/Data/Nat/Big/{Basic,Knuth,Div,Karatsuba,
# Newton,Bits}.lean are copies of leanprover/lean4's
# tests/verif/Verif/Init/Data/Nat/Big/ files at PORT_COMMIT (v4.38.0-rc1, the
# pinned toolchain), built as the `LeanObjectModelVerif` library (lakefile.toml).
# A copy is its upstream file with exactly these changes:
# - a header comment naming the upstream path and commit (`port_header`);
# - the mechanical rewrite of the module prefix in the imports:
#   `import Verif.` and `public import Verif.` become `… LeanObjectModelVerif.`,
#   and nothing else (upstream names `Verif` nowhere else); Basic.lean has no
#   such import (`PORT_NO_IMPORTS`, checked), so this changes nothing there;
# - one replaced proof (`PORT_REPLACE`): Basic.lean's `combine_bytes64` is
#   proved upstream by `bv_decide`, whose proof term rests on an auxiliary
#   axiom (`…_native.bv_decide.ax_…`, which `bv_decide` adds through
#   `Lean.Meta.nativeEqTrue` to stand for a native evaluation), barred here;
#   its proof body (one line, upstream line 40) is replaced by a proof from
#   the standard axioms. Its statement is unchanged.
# `check_port` reconstructs each upstream file from its copy (header removed,
# the rewrite and the replacement undone, each exactly where it must be),
# checks the result's SHA-256 against `PORT_FILES`, then redoes the changes and
# requires the copy back byte for byte. With `LOM_LEAN4_SRC` set (a lean4
# checkout holding PORT_COMMIT, as for the runtime audit) it also requires the
# reconstruction to equal `git show PORT_COMMIT:path` there. The directory
# verif/ holds exactly these six files and no symbolic link (Lake follows a
# linked directory when it expands a glob), lakefile.toml's
# `LeanObjectModelVerif` stanza is exactly PORT_LIB, there is no lakefile.lean
# (which Lake would read instead), and, the TOML parsed, the package's
# options are strict and no target but this library names `autoImplicit` or
# `relaxedAutoImplicit` in any form (`leanOptions`, `moreLeanArgs`, ...): the library's relaxed
# options (`autoImplicit`, which Newton.lean:255 relies on) reach these files
# and no other.

PORT_COMMIT = '4b0b4e960f459d46bcc702df65fcda065cba602f'
PORT_UPSTREAM = 'tests/verif/Verif/Init/Data/Nat/Big/'
PORT_DIR = 'verif/LeanObjectModelVerif/Init/Data/Nat/Big/'
# upstream file, SHA-256 of its bytes at PORT_COMMIT
PORT_FILES = {
    'Basic.lean': '10359bb26981e736437903cb6be567987846c4d4b48c12dba8d812d6f28488b9',
    'Knuth.lean': '65d4cab2f0163a50857d31888b225a9a4d595d3a92f79efbb8f849eb6978d9d4',
    'Div.lean': 'ef60f4eabd866cea8414688e5b0dd8ddc86556b9b14a92b393a7784321732c9c',
    'Karatsuba.lean': 'd0b8d0a0e15073e0dae9593fa284d4fbeefb6ec64caaf563ece4dc7fb532d997',
    'Newton.lean': '7d7f26fa88161a17a7722246490634862cbc79b1bc06edffbd6c4d4192b16a4d',
    'Bits.lean': 'a5858e404ca4e8e671dd9d84a4ab2bcdd08824f982b3daf233b6b8731f57640e',
}
PORT_IMPORT = re.compile(r'^((?:public )?import )Verif\.', re.M)
PORT_IMPORT_BACK = re.compile(r'^((?:public )?import )LeanObjectModelVerif\.', re.M)
# file: (upstream line number, the upstream line, the replacement lines)
PORT_REPLACE = {
    'Basic.lean': (40, '  bv_decide', [
        '  apply UInt64.toNat_inj.mp',
        '  have key : ∀ a b k : Nat, b < 2 ^ k → b ||| a * 2 ^ k = b + a * 2 ^ k := fun a b k hb => by',
        '    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]; omega',
        '  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_toUInt8,',
        '    UInt8.toNat_toUInt64]',
        '  have hv := v.toNat_lt',
        '  generalize v.toNat = n at hv ⊢',
        '  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]',
        '  rw [Nat.mod_eq_of_lt (a := _ * 256) (by omega), Nat.mod_eq_of_lt (a := _ * 65536) (by omega),',
        '    Nat.mod_eq_of_lt (a := _ * 16777216) (by omega), Nat.mod_eq_of_lt (a := _ * 4294967296) (by omega),',
        '    Nat.mod_eq_of_lt (a := _ * 1099511627776) (by omega), Nat.mod_eq_of_lt (a := _ * 281474976710656) (by omega),',
        '    Nat.mod_eq_of_lt (a := _ * 72057594037927936) (by omega)]',
        '  rw [key _ _ 8 (by omega), key _ _ 16 (by omega), key _ _ 24 (by omega), key _ _ 32 (by omega),',
        '    key _ _ 40 (by omega), key _ _ 48 (by omega), key _ _ 56 (by omega)]',
        '  omega']),
}
# the statement the replaced proof proves, upstream lines 35-39, kept as is
PORT_REPLACE_STATEMENT = {
    'Basic.lean': (35, 'public theorem combine_bytes64 (v : UInt64) :'),
}
# upstream files with no `Verif.` import: the prefix rewrite is not among their changes
PORT_NO_IMPORTS = {'Basic.lean'}
PORT_LIB_TOML = {'name': 'LeanObjectModelVerif', 'srcDir': 'verif', 'globs': ['LeanObjectModelVerif.+'],
                 'leanOptions': {'autoImplicit': True, 'relaxedAutoImplicit': True}}
PORT_LIB = ('[[lean_lib]]\nname = "LeanObjectModelVerif"\nsrcDir = "verif"\n'
            'globs = ["LeanObjectModelVerif.+"]\n'
            'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')


def port_header(name):
    imports = 'the imports\' module prefix `Verif.` is written `LeanObjectModelVerif.`'
    if name in PORT_REPLACE:
        ln = PORT_REPLACE[name][0]
        proof = (f'the proof of `ByteArray.combine_bytes64` (upstream line {ln}, `bv_decide`, whose\n'
                 'proof term rests on an axiom standing for a native evaluation) is replaced\n'
                 'by a proof from the standard axioms; its statement is unchanged')
        changed = (f'Changed: {proof}.\n' if name in PORT_NO_IMPORTS
                   else f'Changed: {imports},\nand {proof}.\n')
    else:
        changed = f'Changed: {imports}.\n'
    return ('/-\n'
            'Copied from leanprover/lean4 (https://github.com/leanprover/lean4), the file\n'
            f'{PORT_UPSTREAM}{name} at commit\n'
            f'{PORT_COMMIT} (v4.38.0-rc1),\n'
            'released under the Apache License 2.0 (lean4\'s LICENSE; see NOTICE).\n'
            + changed +
            'scripts/check_copies.py checks this copy against the upstream file.\n'
            'Not trusted (docs/TRUST.md).\n'
            '-/\n')


def port_forward(name, up):
    """The copy of the upstream text `up`."""
    if (name in PORT_NO_IMPORTS) != (PORT_IMPORT.search(up) is None):
        raise ValueError(f'{name}: has `Verif.` imports' if name in PORT_NO_IMPORTS
                         else f'{name}: has no `Verif.` import')
    body = PORT_IMPORT.sub(r'\1LeanObjectModelVerif.', up)
    if name in PORT_REPLACE:
        ln, old, new = PORT_REPLACE[name]
        lines = body.split('\n')
        if len(lines) < ln or lines[ln - 1] != old:
            raise ValueError(f'{name}: upstream line {ln} is not `{old.strip()}`')
        sl, st = PORT_REPLACE_STATEMENT[name]
        if lines[sl - 1] != st:
            raise ValueError(f'{name}: upstream line {sl} is not `{st}`')
        lines[ln - 1:ln] = new
        body = '\n'.join(lines)
    return port_header(name) + body


def port_reverse(name, cp):
    """The upstream text of the copy `cp`, or a ValueError naming what is off."""
    h = port_header(name)
    if not cp.startswith(h):
        raise ValueError(f'{name}: the header is not the port header')
    body = cp[len(h):]
    for k, line in enumerate(body.split('\n'), 1):
        if 'LeanObjectModelVerif' in line and not PORT_IMPORT_BACK.match(line):
            raise ValueError(f'{name}: names `LeanObjectModelVerif` outside an import, line {k}')
        if re.match(r'^(?:public )?import Verif\.', line):
            raise ValueError(f'{name}: an import not rewritten, line {k}')
    body = PORT_IMPORT_BACK.sub(r'\1Verif.', body)
    if name in PORT_REPLACE:
        ln, old, new = PORT_REPLACE[name]
        lines = body.split('\n')
        if lines[ln - 1:ln - 1 + len(new)] != new:
            raise ValueError(f'{name}: the replaced proof of combine_bytes64 is not at line {ln} '
                             f'(after the header) as pinned')
        lines[ln - 1:ln - 1 + len(new)] = [old]
        body = '\n'.join(lines)
    return body


def port_upstream(src, name):
    import subprocess
    try:
        return subprocess.run(['git', '-C', src, 'show', f'{PORT_COMMIT}:{PORT_UPSTREAM}{name}'],
                              check=True, capture_output=True).stdout.decode('utf-8')
    except (OSError, subprocess.CalledProcessError) as e:
        raise ValueError(f'LOM_LEAN4_SRC={src}: cannot read {PORT_COMMIT}:{PORT_UPSTREAM}{name}: {e}')


def port_options(lake):
    """What is off in the parsed lakefile's implicit-binder options: only
    the copies' library may relax them."""
    import tomllib
    try:
        cfg = tomllib.loads(lake)
    except tomllib.TOMLDecodeError as e:
        return [f'does not parse: {e}']
    out = []
    if 'srcDir' in cfg:
        out.append('the package sets a srcDir, so the copies\' library might not read verif/')
    opts = cfg.get('leanOptions', {})
    if opts.get('autoImplicit') is not False or opts.get('relaxedAutoImplicit') is not False:
        out.append('the package\'s leanOptions do not set autoImplicit and relaxedAutoImplicit to false')
    libs = [x for x in cfg.get('lean_lib', []) if x.get('name') == PORT_LIB_TOML['name']]
    if libs != [PORT_LIB_TOML]:
        out.append(f'the {PORT_LIB_TOML["name"]} library is not exactly {PORT_LIB_TOML}')
    rest = {k: v for k, v in cfg.items() if k != 'leanOptions'}
    rest['lean_lib'] = [x for x in cfg.get('lean_lib', []) if x.get('name') != PORT_LIB_TOML['name']]
    rest['package leanOptions, other keys'] = {k: v for k, v in opts.items()
                                               if k not in ('autoImplicit', 'relaxedAutoImplicit')}
    if 'autoimplicit' in repr(rest).lower():
        out.append('a target other than the copies\' library, or another package setting, '
                   'names autoImplicit or relaxedAutoImplicit')
    # read decoded (a TOML escape spells a name too): no other target may
    # name a copied module or read sources under verif/
    for kind in ('lean_lib', 'lean_exe'):
        for x in cfg.get(kind, []):
            if kind == 'lean_lib' and x.get('name') == PORT_LIB_TOML['name']:
                continue
            if 'leanobjectmodelverif' in repr(x).lower():
                out.append(f'the {kind} {x.get("name")!r} names LeanObjectModelVerif')
            sd = os.path.normpath(str(x.get('srcDir', '.'))).replace(os.sep, '/')
            if sd == 'verif' or sd.startswith('verif/'):
                out.append(f'the {kind} {x.get("name")!r} reads sources under verif/')
    return out


def check_port(root):
    """(problems, report lines) of the port."""
    problems = []
    src = os.environ.get('LOM_LEAN4_SRC')
    d = os.path.join(root, 'verif')
    found, links = [], []
    if os.path.islink(d):
        links.append('verif')
    elif os.path.isdir(d):
        for p, ds, fs in os.walk(d):
            for x in ds + fs:
                rel = os.path.relpath(os.path.join(p, x), root).replace(os.sep, '/')
                if os.path.islink(os.path.join(p, x)):
                    links.append(rel)
                elif x in fs:
                    found.append(rel)
    found.sort()
    if links:
        problems.append(f'port: symbolic links under verif/: {sorted(links)}')
    want = sorted(PORT_DIR + n for n in PORT_FILES)
    if found != want:
        problems.append(f'port: verif/ holds {found}, expected exactly {want}')
    if os.path.lexists(os.path.join(root, 'lakefile.lean')):
        problems.append('port: a lakefile.lean, which Lake reads instead of lakefile.toml')
    try:
        lake = open(os.path.join(root, 'lakefile.toml'), encoding='utf-8').read()
    except OSError as e:
        lake = ''; problems.append(f'port: {e}')
    problems += [f'port: lakefile.toml: {q}' for q in port_options(lake)]
    if lake.count(PORT_LIB) != 1:
        problems.append('port: lakefile.toml has not exactly one LeanObjectModelVerif stanza as pinned')
    if lake.count('srcDir = "verif"') != 1 or lake.count('LeanObjectModelVerif') != PORT_LIB.count('LeanObjectModelVerif'):
        problems.append('port: lakefile.toml names verif/ or LeanObjectModelVerif outside the pinned stanza')
    for name, digest in PORT_FILES.items():
        p = os.path.join(root, PORT_DIR, name)
        try:
            with open(p, encoding='utf-8', newline='') as fh:
                cp = fh.read()
            up = port_reverse(name, cp)
            got = hashlib.sha256(up.encode('utf-8')).hexdigest()
            if got != digest:
                raise ValueError(f'{name}: differs from {PORT_UPSTREAM}{name} at {PORT_COMMIT[:8]} '
                                 f'(SHA-256 {got[:16]}, pinned {digest[:16]})')
            if port_forward(name, up) != cp:
                raise ValueError(f'{name}: not the mechanical rewrite of its upstream file')
            if src and port_upstream(src, name) != up:
                raise ValueError(f'{name}: differs from LOM_LEAN4_SRC\'s {PORT_COMMIT[:8]}:{PORT_UPSTREAM}{name}')
        except (OSError, ValueError) as e:
            problems.append(f'port: {e}')
    where = 'and LOM_LEAN4_SRC' if src else '(LOM_LEAN4_SRC unset: the pinned digests only)'
    return problems, [f'port: {len(PORT_FILES)} files of {PORT_UPSTREAM} at {PORT_COMMIT[:8]}, '
                      f'checked against the pins {where}, one proof replaced (Basic.lean:'
                      f'{PORT_REPLACE["Basic.lean"][0]})']


def write_port(root):
    """Write the copies from LOM_LEAN4_SRC (a reviewed regeneration)."""
    src = os.environ.get('LOM_LEAN4_SRC')
    if not src:
        raise ValueError('--write-port needs LOM_LEAN4_SRC')
    for name, digest in PORT_FILES.items():
        up = port_upstream(src, name)
        if hashlib.sha256(up.encode('utf-8')).hexdigest() != digest:
            raise ValueError(f'{name}: the upstream file is not the pinned one')
        p = os.path.join(root, PORT_DIR, name)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w', encoding='utf-8', newline='') as fh:
            fh.write(port_forward(name, up))


def self_test_port(root):
    """Each mutation of a scratch copy of the port must be rejected; returns failures."""
    base, _ = check_port(root)
    if base:
        print('self-test: the port itself fails:'); print('\n'.join(base)); return 1
    files = [PORT_DIR + n for n in PORT_FILES] + ['lakefile.toml']

    def edit(rel, f):
        def g(d):
            p = os.path.join(d, rel)
            with open(p, encoding='utf-8', newline='') as fh:
                t = fh.read()
            t2 = f(t)
            if t2 == t:
                raise RuntimeError(f'mutation changed nothing in {rel}')
            with open(p, 'w', encoding='utf-8', newline='') as fh:
                fh.write(t2)
        return g

    def flip_byte(t):
        i = t.index('theorem val_shiftRight')
        return t[:i] + 'theorem val_shiftRighT' + t[i + len('theorem val_shiftRight'):]

    def add_file(d):
        with open(os.path.join(d, PORT_DIR, 'Extra.lean'), 'w', encoding='utf-8') as fh:
            fh.write('def ours := 1\n')

    def add_lakefile_lean(d):
        with open(os.path.join(d, 'lakefile.lean'), 'w', encoding='utf-8') as fh:
            fh.write('import Lake\n')

    def add_link(d):
        os.makedirs(os.path.join(d, 'elsewhere'))
        with open(os.path.join(d, 'elsewhere', 'Ours.lean'), 'w', encoding='utf-8') as fh:
            fh.write('def ours := 1\n')
        os.symlink(os.path.join(d, 'elsewhere'), os.path.join(d, PORT_DIR, 'Linked'))

    rep = '\n'.join(PORT_REPLACE['Basic.lean'][2])
    mutations = [
        ('a one-byte drift in a port file (Basic.lean)', 'Basic.lean: differs from',
         edit(PORT_DIR + 'Basic.lean', flip_byte)),
        ('a byte appended to a port file (Bits.lean)', 'Bits.lean: differs from',
         edit(PORT_DIR + 'Bits.lean', lambda t: t + ' ')),
        ('the replaced proof changed', 'replaced proof of combine_bytes64 is not at line',
         edit(PORT_DIR + 'Basic.lean', lambda t: t.replace('  omega\n\npublic theorem readU64', '  simp; omega\n\npublic theorem readU64', 1))),
        ('the replaced statement changed', 'Basic.lean: differs from',
         edit(PORT_DIR + 'Basic.lean', lambda t: t.replace('<<< 56) = v := by', '<<< 56) = v ∧ True := by', 1))),
        ('bv_decide restored', 'replaced proof of combine_bytes64 is not at line',
         edit(PORT_DIR + 'Basic.lean', lambda t: t.replace(rep, '  bv_decide', 1))),
        ('an import not rewritten (Knuth.lean)', 'an import not rewritten',
         edit(PORT_DIR + 'Knuth.lean', lambda t: t.replace('import LeanObjectModelVerif.', 'import Verif.', 1))),
        ('the prefix outside an import (Div.lean)', 'outside an import',
         edit(PORT_DIR + 'Div.lean', lambda t: t.replace('namespace Lean.Runtime.Big', 'namespace LeanObjectModelVerif.Lean.Runtime.Big', 1))),
        ('the header changed (Newton.lean)', 'the header is not the port header',
         edit(PORT_DIR + 'Newton.lean', lambda t: t.replace('Not trusted', 'Trusted', 1))),
        ('an extra file under verif/', 'verif/ holds',
         add_file),
        ('the library stanza changed', 'stanza as pinned',
         edit('lakefile.toml', lambda t: t.replace('globs = ["LeanObjectModelVerif.+"]', 'globs = ["LeanObjectModelVerif.+", "LeanObjectModel.+"]', 1))),
        ('a second library on verif/', 'reads sources under verif/',
         edit('lakefile.toml', lambda t: t + '\n[[lean_lib]]\nname = "Other"\nsrcDir = "./verif/"\n')),
        ('another library naming a copied module, escaped', 'names LeanObjectModelVerif',
         edit('lakefile.toml', lambda t: t + '\n[[lean_lib]]\nname = "Other"\nsrcDir = "elsewhere"\n'
              'globs = ["LeanObjectModel\\u0056erif.Init.Data.Nat.Big.Bits"]\n')),
        ('relaxed options on the tests', 'names autoImplicit or relaxedAutoImplicit',
         edit('lakefile.toml', lambda t: t.replace('roots = ["LeanObjectModelTests"]\n',
              'roots = ["LeanObjectModelTests"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n', 1))),
        ('a relaxing argument on the library', 'names autoImplicit or relaxedAutoImplicit',
         edit('lakefile.toml', lambda t: t.replace('[[lean_lib]]\nname = "LeanObjectModel"\n',
              '[[lean_lib]]\nname = "LeanObjectModel"\nmoreLeanArgs = ["-DautoImplicit=true"]\n', 1))),
        ('the package relaxed', 'the package\'s leanOptions do not set',
         edit('lakefile.toml', lambda t: t.replace('[leanOptions]\nautoImplicit = false', '[leanOptions]\nautoImplicit = true', 1))),
        ('a lakefile.lean', 'a lakefile.lean', add_lakefile_lean),
        ('a package srcDir', 'the package sets a srcDir',
         edit('lakefile.toml', lambda t: 'srcDir = "."\n' + t)),
        ('a linked directory under verif/', 'symbolic links under verif/', add_link),
        ('Basic\'s header claiming the import rewrite', 'Basic.lean: the header is not the port header',
         edit(PORT_DIR + 'Basic.lean', lambda t: t.replace('Changed: the proof',
              "Changed: the imports' module prefix `Verif.` is written `LeanObjectModelVerif.`,\nand the proof", 1))),
    ]
    failed = 0
    for desc, want, mut in mutations:
        d = tempfile.mkdtemp(prefix='check-port-', dir=os.environ.get('TMPDIR', '/var/tmp'))
        try:
            for rel in files:
                os.makedirs(os.path.dirname(os.path.join(d, rel)) or d, exist_ok=True)
                shutil.copyfile(os.path.join(root, rel), os.path.join(d, rel))
            mut(d)
            probs, _ = check_port(d)
        except RuntimeError as e:
            print(f'self-test: {e}'); failed += 1; continue
        finally:
            shutil.rmtree(d)
        hit = [q for q in probs if want in q]
        if hit:
            print(f'self-test: rejected: {desc}: {hit[0][:140]}')
        elif probs:
            print(f'self-test: rejected for another reason: {desc}: {probs[0][:140]}'); failed += 1
        else:
            print(f'self-test: ACCEPTED: {desc}'); failed += 1
    if not failed:
        print(f'self-test: the port check rejects each of {len(mutations)} mutations, each for its reason')
    return failed


def main(argv):
    args = argv[1:]
    if args and args[0] == '--self-test':
        root = args[1] if len(args) > 1 else '.'
        return self_test(root) or self_test_port(root)
    if args and args[0] == '--write-pins':
        try:
            write_pins(args[1] if len(args) > 1 else '.')
        except ValueError as e:
            print(e); return 1
        return 0
    if args and args[0] == '--write-port':
        try:
            write_port(args[1] if len(args) > 1 else '.')
        except ValueError as e:
            print(e); return 1
        return 0
    show = None
    if args and args[0] == '--show':
        show, args = args[1], args[2:]
    root = args[0] if args else '.'
    problems, report = check(root, show)
    pprobs, preport = check_port(root)
    problems += pprobs
    for line in report + preport:
        print(f'check-copies: {line}')
    if problems:
        print('\n'.join(problems)); return 1
    print('check-copies: OK'); return 0

if __name__ == '__main__':
    sys.exit(main(sys.argv))
