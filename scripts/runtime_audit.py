#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The runtime source audit of the trusted sources (`GRAMMARS`): the decimal split path's grammar,
gcd's, the deletion loop's labelled steps, the target-platform and `m_rc` premise rows of
docs/TRUST.md, and every other row of docs/TRUST.md that cites the runtime by line (`ROWS`).

Usage: python3 -I scripts/runtime_audit.py [ROOT]
       python3 -I scripts/runtime_audit.py --self-test [ROOT]

LeanObjectModel/DecGrammar.lean, LeanObjectModel/GcdGrammar.lean and
LeanObjectModel/OwnDel.lean are trusted readings of the runtime's decimal
printing, `lean_nat_gcd` and `lean_dec_ref_cold`'s deletion loop
(docs/TRUST.md); the target-platform row of docs/TRUST.md is the premise
that the target is little-endian LP64, and its `m_rc` premise row the
premise on the inline count accesses, with where a skipping drop is
linearized (each row read alone: `trust_row`). Every other row of
docs/TRUST.md citing the runtime's lines is a grammar too (`ROWS`), found by
its Definition cell's start (`row_locate`; the copied relation `OwnStepS`
`alloc`, by its copied-relations row: `trust_copy_row`), its sites under its
own prefix; a line of docs/TRUST.md that cites a source by line and is no row
the audit reads fails, as does a line number with no file
(`` `fn` 1896 ``, `lines 454-471`) or apart from its file in a row.
Citations of mimalloc's sources (`FOREIGN`, no checkout of them pinned) are
not hashed: they are counted and listed by exact name, in the allocation row
only (`FOREIGN_ROWS`). Each paragraph of docs/TRUST.md is also read joined
across its line breaks, so a citation broken by soft wraps is still seen.
A grammar's docstrings cite the runtime source by `file:line` or
`file:first-last`, the file by its name or a path suffix (`Big/Div.lean`,
`ByteArray/Basic.c`): a citation with a directory names the one
canonical file with that suffix (`PATHS`), a bare name its file in
`CANON`. scripts/runtime_audit.pins pins ranges, each row a site name,
origin, path in the Lean repository, lines, and the SHA-256 of those
lines at the pinned commit; only the rows are hashed, and a citation is
covered by the digest of the pinned range it lies in. This check fails
closed:

- `LOM_LEAN4_SRC` must name a git checkout of leanprover/lean4 holding the
  pinned commit; the ranges are read with `git show COMMIT:PATH`, never
  from the working tree. Unset, or a missing commit or blob, fails.
  `LOM_AUDIT_OPTOUT=1` skips the check and prints that it did (an
  opted-out run is not evidence for a change touching the pins, a
  grammar or a row of docs/TRUST.md citing the runtime);
- the `toolchain` line must equal lean-toolchain, and the `review` line
  must name that toolchain and the pinned commit: a commit or toolchain
  moved without a recorded review fails (the line binds no row);
- every site in `SITES` (this script's inventory, kept by hand from the
  grammar's definitions) has exactly one row, and every row is a site;
- every row's range is within its file and its digest matches;
- an origin `toolchain-lean` row's lines equal the installed toolchain's
  copy (`lean --print-prefix`): its Lean sources and `lean.h`;
- the grammars' prefixes are distinct, and each site belongs to one
  grammar (its prefix: `dec.`, `plat.`, `gcd.`, `del.`, `rc.`, or a
  `ROWS` row's); every `.lean`, `.c`, `.cpp`, `.h`, `.in`, `.txt`, `.cmake`
  or `.mk` (`EXT`) followed by a colon and a digit, with spaces, emphasis
  or backticks either side of the colon, or within three
  other characters by a digit, `L` and a digit or `line` and a digit
  (`LOOSE`) in a grammar is in a citation the audit reads, its file the whole name before the `:`, its range ending
  with no other range syntax after it; every citation is a forward range and
  lies inside a pinned range of that grammar's sites in the file it
  names; and every pinned range is cited with exactly its endpoints at
  least once by its grammar.

Prints a summary line and exits 0, or the problems and exits 1.
`--self-test` runs the check on mutated copies of the pins, the grammars
and docs/TRUST.md and requires each to fail for its reason.
"""
import functools
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

# Each grammar: its site prefix, its source, and its name in the summary. A
# source is a file, or a pair (file, cell): the one row of docs/TRUST.md's
# `## Trusted definitions` table whose Definition cell is `cell` (`trust_row`).
TRUST = 'docs/TRUST.md'
PLATFORM_CELL = 'the target platform (LP64)'
M_RC_CELL = 'the `m_rc` premise (PLAN.md, *Concurrency, and the `m_rc` premise*)'
GRAMMARS = (
    ('dec', 'LeanObjectModel/DecGrammar.lean', 'the decimal grammar'),
    ('plat', (TRUST, PLATFORM_CELL), 'the target-platform row'),
    ('gcd', 'LeanObjectModel/GcdGrammar.lean', 'the gcd grammar'),
    ('del', 'LeanObjectModel/OwnDel.lean', 'the deletion steps'),
    ('rc', (TRUST, M_RC_CELL), 'the `m_rc` premise row'),
)
# The other rows of docs/TRUST.md that cite the runtime by line, each its own grammar:
# its site prefix and the row's key: `('row', p)`, the one trusted-definitions row whose
# Definition cell starts with `p`, or `('copy', c, part)`, the copied-relations row with
# Copy `c` and Part `part` (`row_locate`). Kept by hand: a row that cites the runtime and
# is none of these, or of the two rows above, fails (`unread_lines`).
ROWS = (
    ('box', ('row', '`box`')),
    ('abi', ('row', '`AbiVal`')),
    ('scalar', ('row', 'scalar `LeanRepr` instances (`UInt8`')),
    ('view', ('row', '`EncodesView`')),
    ('objrepr', ('row', 'object `LeanRepr` instances (`ByteArray`')),
    ('boxed', ('row', '`BoxedBytes`')),
    ('io', ('row', 'the `LeanRepr` instances of `ST.Out` and `EST.Out`')),
    ('borrow', ('row', '`BorrowKept`')),
    ('alloc', ('row', '`Outcome`')),
    ('sfield', ('row', '`ScalarKind` (`size`')),
    ('drop', ('row', '`AllocView.blocks`')),
    ('big', ('row', '`bigHdr`')),
    ('bigsmall', ('row', '`NatBigUnPre`')),
    ('bigother', ('row', '`NatOverflowMul`')),
    ('apply', ('row', '`ObjBody.mapFields`')),
    ('call', ('row', '`argRefs`')),
    ('rpriv', ('row', '`ResultPrivate`')),
    ('ilift', ('row', '`ILiftsP`')),
    ('aprim', ('row', '`ApplyPrim`')),
    ('backing', ('row', '`GState.BackingKept`')),
    ('kind', ('row', '`ThunkLife`')),
    ('tclaim', ('row', '`RunState.thunkClaim`')),
    ('force', ('row', '`Unshared`')),
    ('ledger', ('row', '`InFlight` (`target`')),
    ('headroom', ('row', '`Headroom`')),
    ('mark', ('row', '`isUnshared`')),
    ('stale', ('row', '`staleTo`')),
    ('gstate', ('row', '`GState` (`V`')),
    ('incadj', ('row', '`IncAdjust`')),
    ('incland', ('row', '`IncLand`')),
    ('split', ('row', '`GState.SharedLive`')),
    ('fixed', ('row', '`ObjBody.fixed`')),
    ('park', ('row', '`GState.callPark`')),
    ('callw', ('row', '`GState.callW`')),
    ('access', ('row', '`AccessibleS`')),
    ('laid', ('row', '`RunState.Laid`')),
    ('markret', ('row', '`MarkLocal`')),
    ('temp', ('row', '`TempEv` (`inc`')),
    ('rel', ('row', '`RelAct` (`check`')),
    ('delact', ('row', '`DelReader`')),
    ('dels', ('row', '`DelsEdit` (`keep`')),
    ('actor', ('row', '`ActorWitness.ActorId`')),
    ('episode', ('row', '`EpisodeReplay.Context`')),
    ('gcdrow', ('row', '`gcdBitLen`')),
    ('dropledger', ('row', '`DropLedgerOK`')),
    ('excl', ('row', '`StaleOnly`')),
    ('copyarr', ('row', '`CopyArrayPreGlobal`')),
    ('copyAlloc', ('copy', '`OwnStepS`', '`alloc`')),
    ('getwin', ('row', '`RunState.callWin`')),
    ('phaserd', ('row', '`PhaseRD`')),
    ('copyPrim', ('copy', '`OwnStepS`', '`prim`')),
    ('copyUpdate', ('copy', '`OwnStepS`', '`update`')),
    ('copyThunk', ('copy', '`OwnStepS`', '`thunk`')),
    ('copyRefx', ('copy', '`OwnStepS`', '`refx`')),
    ('copyWalk', ('copy', '`OwnStepS`', '`walk`')),
)
GRAMMARS = GRAMMARS + tuple((k, (TRUST, key), f'the row `{key[1]}`') for k, key in ROWS)
ROW_PREFIXES = {k for k, _ in ROWS}
GRAMMAR = GRAMMARS[0][1]
PINS = 'scripts/runtime_audit.pins'
ORIGINS = ('toolchain-lean', 'upstream-git')
# Each canonical file: its path in the Lean repository and its origin. A row's
# path must be one of these, under its origin.
PATHS = {
    'src/Init/Data/Nat/BigRuntime.lean': 'toolchain-lean',
    'src/Init/Data/Nat/Big/Basic.lean': 'toolchain-lean',
    'src/Init/Data/Nat/Big/Div.lean': 'toolchain-lean',
    'src/Init/Prelude.lean': 'toolchain-lean',
    'src/Init/Data/SInt/Basic.lean': 'toolchain-lean',
    'src/Lean/Compiler/LCNF/EmitC.lean': 'toolchain-lean',
    'src/Lean/Compiler/LCNF/ToImpure.lean': 'toolchain-lean',
    'src/Lean/Compiler/LCNF/ToImpureType.lean': 'toolchain-lean',
    'src/Lean/Compiler/LCNF/ResetReuse.lean': 'toolchain-lean',
    'src/Lean/Compiler/LCNF/ExplicitRC.lean': 'toolchain-lean',
    'src/include/lean/lean.h': 'toolchain-lean',
    'src/runtime/object.cpp': 'upstream-git',
    'src/runtime/mimalloc.cpp': 'upstream-git',
    'src/runtime/platform.cpp': 'upstream-git',
    'src/runtime/io.cpp': 'upstream-git',
    'src/runtime/object.h': 'upstream-git',
    'src/runtime/compact.cpp': 'upstream-git',
    'src/runtime/apply.cpp': 'upstream-git',
    'src/runtime/sharecommon.cpp': 'upstream-git',
    'src/runtime/thread.cpp': 'upstream-git',
    'src/runtime/interrupt.cpp': 'upstream-git',
    'src/library/module.cpp': 'upstream-git',
    'src/library/dynlib.cpp': 'upstream-git',
    'src/util/shell.cpp': 'upstream-git',
    'src/stdlib.make.in': 'upstream-git',
    'stage0/stdlib/Init/Data/Nat/BigRuntime.c': 'upstream-git',
    'stage0/stdlib/Init/Data/Nat/Big/Basic.c': 'upstream-git',
    'stage0/stdlib/Init/Data/Nat/Big/Div.c': 'upstream-git',
    'stage0/stdlib/Init/Data/Nat/Big/Mul.c': 'upstream-git',
    'stage0/stdlib/Init/Data/ByteArray/Basic.c': 'upstream-git',
    'stage0/stdlib/Init/Data/Repr.c': 'upstream-git',
}
# Each bare cited file name, bound to the one path and origin a citation of it
# means, so a citation `Div.c:N` checks only that file.
CANON = {
    'BigRuntime.lean': ('toolchain-lean', 'src/Init/Data/Nat/BigRuntime.lean'),
    'Basic.lean': ('toolchain-lean', 'src/Init/Data/Nat/Big/Basic.lean'),
    'Div.lean': ('toolchain-lean', 'src/Init/Data/Nat/Big/Div.lean'),
    'Prelude.lean': ('toolchain-lean', 'src/Init/Prelude.lean'),
    'EmitC.lean': ('toolchain-lean', 'src/Lean/Compiler/LCNF/EmitC.lean'),
    'platform.cpp': ('upstream-git', 'src/runtime/platform.cpp'),
    'lean.h': ('toolchain-lean', 'src/include/lean/lean.h'),
    'object.cpp': ('upstream-git', 'src/runtime/object.cpp'),
    'mimalloc.cpp': ('upstream-git', 'src/runtime/mimalloc.cpp'),
    'BigRuntime.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/BigRuntime.c'),
    'Basic.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/Big/Basic.c'),
    'Div.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/Big/Div.c'),
    'Repr.c': ('upstream-git', 'stage0/stdlib/Init/Data/Repr.c'),
    'Mul.c': ('upstream-git', 'stage0/stdlib/Init/Data/Nat/Big/Mul.c'),
    'ToImpure.lean': ('toolchain-lean', 'src/Lean/Compiler/LCNF/ToImpure.lean'),
    'ToImpureType.lean': ('toolchain-lean', 'src/Lean/Compiler/LCNF/ToImpureType.lean'),
    'ResetReuse.lean': ('toolchain-lean', 'src/Lean/Compiler/LCNF/ResetReuse.lean'),
    'ExplicitRC.lean': ('toolchain-lean', 'src/Lean/Compiler/LCNF/ExplicitRC.lean'),
    'io.cpp': ('upstream-git', 'src/runtime/io.cpp'),
    'object.h': ('upstream-git', 'src/runtime/object.h'),
    'compact.cpp': ('upstream-git', 'src/runtime/compact.cpp'),
    'apply.cpp': ('upstream-git', 'src/runtime/apply.cpp'),
    'sharecommon.cpp': ('upstream-git', 'src/runtime/sharecommon.cpp'),
    'thread.cpp': ('upstream-git', 'src/runtime/thread.cpp'),
    'interrupt.cpp': ('upstream-git', 'src/runtime/interrupt.cpp'),
    'module.cpp': ('upstream-git', 'src/library/module.cpp'),
    'dynlib.cpp': ('upstream-git', 'src/library/dynlib.cpp'),
    'shell.cpp': ('upstream-git', 'src/util/shell.cpp'),
    'stdlib.make.in': ('upstream-git', 'src/stdlib.make.in'),
}
# Cited sources outside the Lean repository, by the exact name a citation
# gives: mimalloc's, at the version Lean v4.38.0-rc1 builds (the allocation
# row cites it by line). No checkout of it is pinned, so these citations are
# listed rather than hashed, and each run counts them; only in the rows of
# `FOREIGN_ROWS` (by `ROWS` prefix): elsewhere, as a citation of any other
# file outside `PATHS`, they fail.
FOREIGN = {
    'src/alloc/alloc.c': 'mimalloc v3.6.1',
    'src/alloc/free.c': 'mimalloc v3.6.1',
    'src/alloc/page-queue.c': 'mimalloc v3.6.1',
    'doc/mimalloc-doc.h': 'mimalloc v3.6.1',
}
FOREIGN_ROWS = ('alloc',)


def resolve(name):
    """The canonical path a cited file means: a bare name's in `CANON`, a path
    suffix's the one canonical path ending in it; `None` if none or several."""
    if '/' not in name:
        c = CANON.get(name)
        return c[1] if c else None
    hits = [p for p in PATHS if p == name or p.endswith('/' + name)]
    return hits[0] if len(hits) == 1 else None


def source_file(src):
    """The file a grammar's source is read from."""
    return src if isinstance(src, str) else src[0]


def source_label(src):
    if isinstance(src, str):
        return src
    if isinstance(src[1], tuple):
        return f'{src[0]} (the row `` {" ".join(src[1][1:])} ``)'
    return f'{src[0]} (the row `{src[1]}`)'




TRUST_HEADING = '## Trusted definitions'
TRUST_HEADER = '| Definition | File | What it claims | Evidence |'
TRUST_SEP = re.compile(r'\|(?: *:?-{3,}:? *\|){4}')
# A line before the heading that could open a block hiding what follows:
# a code fence or HTML (three backticks or tildes, or a `<` and a letter,
# `!`, `/` or `?`, first after any indentation, block quote or list
# markers), or a `---` (on line 1, YAML front matter; elsewhere a rule or
# a setext underline, refused alike).
# HTML or a link (a tag, a comment's end, a link destination or reference),
# whose text a reader may not see; read outside code spans, which show
# their text literally (`strip_code_spans`).
HIDING = re.compile(r'<[A-Za-z!/?]|-->|\]\(|\]\[')


def strip_code_spans(t):
    """`t` with its code spans removed, read as CommonMark does: a run of
    backticks after an odd number of backslashes starts with an escaped,
    literal backtick; a run opens a span closed by the next run of the same
    length (backslashes inside a span are literal); an unclosed run is
    literal text."""
    out, i = [], 0
    while i < len(t):
        if t[i] != '`':
            out.append(t[i]); i += 1
            continue
        j = i
        while j < len(t) and t[j] == '`':
            j += 1
        k = i
        while k > 0 and t[k - 1] == '\\':
            k -= 1
        start = i
        if (i - k) % 2:
            out.append('`'); start = i + 1
        if start < j:
            m = re.compile(r'(?<!`)`{%d}(?!`)' % (j - start)).search(t, j)
            if m:
                i = m.end()
                continue
            out.append(t[start:j])
        i = j
    return ''.join(out)


def hidden(row):
    """Whether a table row holds HTML or a link outside code spans, each
    cell read alone (a table's cells are split at `|` before code spans are
    read, so a backtick in one cell pairs with none in another)."""
    return any(HIDING.search(strip_code_spans(c)) for c in re.split(r'(?<!\\)\|', row))


TRUST_OPENER = re.compile(r'^(?:---\s*$|[\s>*+\-\d.)]*(?:```|~~~|<[A-Za-z!/?]))')


def trust_row(text, cell):
    """The trusted-definitions table's row whose Definition cell is `cell`,
    failing closed by structure rather than by emulating Markdown:
    - anywhere in `text`, exactly one heading starting `Trusted
      definitions` or `Trusted Definitions` (an ATX heading of any level,
      indentation, quoting or closing `#`s, or a setext heading's title
      over its `=` or `-` underline), and exactly one line holding `cell`
      as a `|`-delimited cell;
    - the heading exactly `TRUST_HEADING` at column 0, after a blank line
      or at the start; no line before it a fence or HTML (`TRUST_OPENER`),
      so no block is open there to hide the section;
    - after it and blank lines, `TRUST_HEADER` and a four-column separator
      at column 0; the table the lines starting `|` at column 0 that follow
      with no break; the row among them, four cells (an escaped `\\|` is
      no cell boundary), the first `cell`, with no HTML, link or comment
      marker (a citation in a link destination or a tag would be read but
      not seen) and no `file N` citation (one the audit cannot read).
    Returns (row, None), or (None, the problem)."""
    lines = text.split('\n')
    atx = re.compile(r'[\s>]*#{1,6}[ \t]+Trusted [Dd]efinitions\b.*')
    under = re.compile(r'[\s>]*(?:=+|-+)\s*')
    heads = [k for k, l in enumerate(lines)
             if atx.fullmatch(l) or (re.fullmatch(r'[\s>]*Trusted [Dd]efinitions\b.*', l)
                                     and k + 1 < len(lines) and under.fullmatch(lines[k + 1]))]
    if len(heads) != 1:
        return None, f'has {len(heads)} `Trusted definitions` headings, not one'
    k = heads[0]
    if lines[k] != TRUST_HEADING or (k > 0 and lines[k - 1].strip() != ''):
        return None, f'has its `Trusted definitions` heading other than `{TRUST_HEADING}` at column 0 after a blank line'
    opener = [n for n in range(k) if TRUST_OPENER.search(lines[n])]
    if opener:
        return None, (f'has a fence or HTML line before its `Trusted definitions` heading (line {opener[0] + 1}), '
                      'which could hide the section')
    cellpat = re.compile(r'(?:^|(?<!\\)\|)[ \t]*' + re.escape(cell) + r'[ \t]*(?<!\\)\|')
    mine = [n for n, l in enumerate(lines) if cell in l and cellpat.search(l)]
    if len(mine) != 1:
        return None, f'has {len(mine)} lines with a cell `{cell}`, not one'
    i = k + 1
    while i < len(lines) and lines[i].strip() == '':
        i += 1
    if not (i + 1 < len(lines) and lines[i] == TRUST_HEADER and TRUST_SEP.fullmatch(lines[i + 1])):
        return None, 'has no four-column trusted-definitions table right after its heading'
    table = []
    for n in range(i, len(lines)):
        if not lines[n].startswith('|'):
            break
        table.append(n)
    n = mine[0]
    if n not in table[2:]:
        return None, f'has its row `{cell}` outside the trusted-definitions table'
    row = lines[n]
    if hidden(row):
        return None, (f'has its row `{cell}` with HTML or a link, whose text a reader may not see '
                      '(a citation must be visible)')
    if APART.search(row):
        return None, f'has its row `{cell}` with a file and a line number apart, a citation the audit cannot read'
    if BARE.search(row):
        return None, f'has its row `{cell}` with a line number and no file, a citation the audit cannot read'
    t = row.strip()
    cells = [c.strip() for c in re.split(r'(?<!\\)\|', t[1:-1])] if t.endswith('|') else []
    if len(cells) != 4 or cells[0] != cell:
        return None, f'has its row `{cell}` other than four cells, the first `{cell}`'
    return row, None


COPY_HEADING = '### Copied relations'
COPY_HEADER = '| Copy | Part | Change | Text |'


def trust_copy_row(text, copy, part):
    """The copied-relations table's row with Copy cell `copy` and Part cell
    `part`, by the guards of `trust_row`: exactly one heading starting
    `Copied relations` anywhere, exactly `COPY_HEADING` at column 0 after a
    blank line, no fence or HTML line before it; the first line starting
    `|` after it `COPY_HEADER` and a four-column separator (prose between,
    none of it starting `|`); exactly one line anywhere whose first two
    cells are `copy` and `part`, in that table, with no HTML, link or
    `file N` citation and four cells. Returns (row, None), or (None, the
    problem)."""
    lines = text.split('\n')
    atx = re.compile(r'[\s>]*#{1,6}[ \t]+Copied [Rr]elations\b.*')
    under = re.compile(r'[\s>]*(?:=+|-+)\s*')
    heads = [k for k, l in enumerate(lines)
             if atx.fullmatch(l) or (re.fullmatch(r'[\s>]*Copied [Rr]elations\b.*', l)
                                     and k + 1 < len(lines) and under.fullmatch(lines[k + 1]))]
    if len(heads) != 1:
        return None, f'has {len(heads)} `Copied relations` headings, not one'
    k = heads[0]
    if lines[k] != COPY_HEADING or (k > 0 and lines[k - 1].strip() != ''):
        return None, f'has its `Copied relations` heading other than `{COPY_HEADING}` at column 0 after a blank line'
    opener = [n for n in range(k) if TRUST_OPENER.search(lines[n])]
    if opener:
        return None, (f'has a fence or HTML line before its `Copied relations` heading (line {opener[0] + 1}), '
                      'which could hide the section')
    key = re.compile(r'\|[ \t]*' + re.escape(copy) + r'[ \t]*(?<!\\)\|[ \t]*' + re.escape(part) + r'[ \t]*(?<!\\)\|')
    mine = [n for n, l in enumerate(lines) if part in l and key.match(l.lstrip(' \t>'))]
    if len(mine) != 1:
        return None, f'has {len(mine)} lines with the copied-relations cells `{copy}` and `{part}`, not one'
    i = next((n for n in range(k + 1, len(lines)) if lines[n].startswith('|')), None)
    between = [n for n in range(k + 1, i if i is not None else len(lines))
               if TRUST_OPENER.search(lines[n]) or re.match(r'[\s>]*#', lines[n])
               or under.fullmatch(lines[n]) and lines[n].strip()]
    if between:
        return None, (f'has a fence, HTML or heading line between its `Copied relations` heading and its '
                      f'table (line {between[0] + 1}), which could hide the table or end the section')
    if i is None or not (i + 1 < len(lines) and lines[i] == COPY_HEADER and TRUST_SEP.fullmatch(lines[i + 1])):
        return None, 'has no four-column copied-relations table after its heading'
    table = []
    for n in range(i, len(lines)):
        if not lines[n].startswith('|'):
            break
        table.append(n)
    n = mine[0]
    if n not in table[2:]:
        return None, f'has its row `{copy}` `{part}` outside the copied-relations table'
    row = lines[n]
    if hidden(row):
        return None, (f'has its row `{copy}` `{part}` with HTML or a link, whose text a reader may not see '
                      '(a citation must be visible)')
    if APART.search(row):
        return None, f'has its row `{copy}` `{part}` with a file and a line number apart, a citation the audit cannot read'
    if BARE.search(row):
        return None, f'has its row `{copy}` `{part}` with a line number and no file, a citation the audit cannot read'
    t = row.strip()
    cells = [c.strip() for c in re.split(r'(?<!\\)\|', t[1:-1])] if t.endswith('|') else []
    if len(cells) != 4 or cells[:2] != [copy, part]:
        return None, f'has its row `{copy}` `{part}` other than four cells, the first two `{copy}` and `{part}`'
    return row, None


# A table line's first cell: to the first `|` not after a backslash.
FIRST_CELL = re.compile(r'\|((?:[^|]|(?<=\\)\|)*)')


def row_locate(text, key):
    """The row a `ROWS` key names: `('row', p)`, the trusted-definitions row
    `trust_row` finds for the one Definition cell in the file starting `p`
    (a table line's first cell); `('copy', c, part)`, `trust_copy_row`'s."""
    if key[0] == 'copy':
        return trust_copy_row(text, key[1], key[2])
    firsts = []
    for l in text.split('\n'):
        t = l.lstrip(' \t>')
        if t.startswith('|'):
            c = FIRST_CELL.match(t).group(1).strip() if t.count('|') > 1 else ''
            if c.startswith(key[1]):
                firsts.append(c)
    if len(firsts) != 1:
        return None, f'has {len(firsts)} rows whose first cell starts `` {key[1]} ``, not one'
    return trust_row(text, firsts[0])


def read_source(root, src):
    """A grammar's text, and the problem reading it (or None)."""
    text = open(os.path.join(root, source_file(src))).read()
    if isinstance(src, str):
        return text, None
    row, prob = row_locate(text, src[1]) if isinstance(src[1], tuple) else trust_row(text, src[1])
    return (row or ''), (f'{src[0]} {prob}' if prob else None)


# The cited source files' extensions: Lean, C and C++ sources and headers,
# and the build's files (`src/stdlib.make.in`, `CMakeLists.txt`, `.cmake`, `.mk`).
EXT = r'(?:lean|c|cpp|h|in|txt|cmake|mk)'
# A file name and a line number apart (`object.cpp 12`, `` `lean.h` 3 ``): a
# citation the audit cannot read.
APART = re.compile(r'\.' + EXT + r'`?\s+\d')
# A line number with no file at all: `lines 454-471`, or a code name and a
# bare line number or range (`` `lean_nat_add` 1896 ``): read as a citation
# the audit cannot read, as is a parenthesized range after a code name
# (`` `lean_dec_ref` (749-755) ``). (Two digits alone, as in `` `VA_BITS` 48 ``,
# are not, nor a parenthesized number, a value as in `` `decSplitDigits` (160) ``.)
BARE = re.compile(r'\blines? \d|`[^`\s][^`\n]*`(?:\s+\d{3,5}\b|[ \t]*\(?[ \t]*\d{1,5}[ \t]*[-\u2013\u2014][ \t]*\d{1,5}\b)')


def unread_lines(text, rows):
    """The lines of docs/TRUST.md that cite the runtime's lines (a citation,
    one the audit cannot read, or a file and a line number apart) and are
    none of `rows`, the rows the grammars read."""
    mine = set(rows)
    pats = (CITE, LOOSE, APART, BARE)
    lines = text.split('\n')
    out = []
    for n, l in enumerate(lines, 1):
        if l in mine:
            continue
        if any(p.search(l) for p in pats):
            out.append(n)
            continue
    # a citation across soft wraps: each run of consecutive nonblank lines
    # that are no rows, read joined (by a space and by nothing), any match
    # spanning a line break reported at the line where it starts
    run = []
    for n, l in enumerate(lines + [''], 1):
        if l.strip() and l not in mine:
            run.append(n)
            continue
        if len(run) > 1:
            parts = [lines[run[0] - 1].rstrip()] + [lines[k - 1].strip(' \t>').rstrip() for k in run[1:]]
            for sep in (' ', ''):
                starts, pos = [], 0
                for t in parts:
                    starts.append(pos); pos += len(t) + len(sep)
                joined = sep.join(parts)
                for p in pats:
                    for m in p.finditer(joined):
                        i = max(k for k, st in enumerate(starts) if st <= m.start())
                        if m.end() > starts[i] + len(parts[i]) and run[i] not in out:
                            out.append(run[i])
        run = []
    out.sort()
    return out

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
    'dec.nestedReprChunk': "the scope's premise (the callee's Nat.reprFast call on a chunk)",
    'dec.nestedReprTop': "the scope's premise (the callee's Nat.reprFast call on the top chunk)",
    'dec.renderOnce': "the scope's excluded caller (Nat.reprFast and its boxed wrapper)",
    'dec.reprLt': "the scope's excluded caller (its comparisons' dispatch)",
    'dec.reprBigLt': "the scope's excluded caller (the second comparison's retain and drop)",
    'dec.childDec': 'DecDropSite.pairSlot1',
    'dec.delCore': 'DecDropSite.pairSlot1, DecActOp.retirePair',
    'dec.zeroAlloc': 'DecActOp.zeroAlloc',
    'dec.mkArray': 'decFillW, DecEvExp.fill',
    'dec.onceCold': "the scope's premise and its excluded caller (the cold lean_obj_once path)",
    'dec.incRefN': 'DecActOp.incImm, incSkip, incCheck',
    'dec.decRef': 'DecActOp.decWhole, relCheck',
    'dec.allocArray': 'DecActOp.fillAlloc',
    'dec.privFill': 'DecPrivForm (the one array adopted size first: the fill, fillAlloc)',
    'dec.privEmptyPows': 'DecPrivForm (an empty array with capacity, encoded at adoption)',
    'dec.privEmptyAcc': 'DecPrivForm, DecActOp.accAlloc (the root accumulator, empty, encoded)',
    'dec.privEmptySmall': 'DecPrivForm (an empty array with capacity, encoded at adoption)',
    'dec.privEmptyDigits': 'DecPrivForm (outside the decimal path: ofDigitsDC, parsing)',
    'dec.privReprArrayInit': 'DecPrivForm (outside the call: a closed-term initializer at module initialization)',
    'dec.privPushGrow': 'DecPrivForm (an exclusive full array grown by lean_array_push)',
    'plat.numBits': "System.Platform.getNumBits, numBits, numBits_eq (the row's premise numBits = 64)",
    'plat.nbits': "the row's premise (lean_system_platform_nbits)",
    'plat.maxBytes': "Layout.bigMaxBytes (maxBytes' 64-bit case)",
    'plat.smallIntBound': "Layout.maxSmallInt, SmallInt (smallIntBound's 64-bit case)",
    'plat.scalarToInt64': "SmallInt, Int64ToInt (scalarToInt64's 64-bit case)",
    'plat.ofIntMag': "IntResultFrom (ofIntMag's small test)",
    'plat.natSizeInBytes': "natSizeBytes (the scalar case's 8)",
    'plat.usizeSize': "USize's 2 ^ 64 (the USize instance)",
    'plat.isize': 'ISize over USize (the ISize instance)',
    'plat.smallInt': 'Layout.maxSmallInt, Layout.minSmallInt',
    'plat.header': "the header's layout, m_rc's int",
    'plat.intToInt': "SmallInt (lean_int_to_int's 64-bit case)",
    'plat.scalarToInt': "SmallInt (the scalar Int conversions' 64-bit case)",
    'plat.intDiv': "the scalar Int division's 64-bit case",
    'plat.intDivExact': "the scalar Int exact division's 64-bit case",
    'plat.intMod': "the scalar Int modulus's 64-bit case",
    'plat.intEdiv': "the scalar Int Euclidean division's 64-bit case",
    'plat.intEmod': "the scalar Int Euclidean modulus's 64-bit case",
    'plat.boxU32': "the UInt32 and Int32 instances (lean_box_uint32's tagged scalar)",
    'plat.scalarLit': "static constructors' scalar literal",
    'plat.scalarLitEmit': "static constructors' scalar literal (the emitter)",
    'plat.getNext': "the deletion worklist's link (Packable)",
    'plat.setNext': "the deletion worklist's link and its 48-bit packing (Packable)",
    'plat.ctorMem': "the constructor's last size_t word cleared",
    'plat.allocCtorEmit': 'the dynamic constructor size',
    'plat.maxSmallNat': 'Layout.maxSmallNat (SIZE_MAX >> 1)',
    'plat.sizeEq': "size_t is a pointer's size",
    'plat.box': 'box, unbox, addrSpace (the 64-bit size_t)',
    'plat.usizeChecked': "the size_t arithmetic's overflow checks",
    'plat.natShift': "the scalar Nat shifts' word width",
    'plat.layouts': "Layout's body offsets (ctor, array, sarray, string, closure, ref, thunk)",
    'plat.layouts2': "Layout's body offsets (task, promise, external)",
    'plat.allocCtor': 'the constructor allocation size',
    'plat.allocClosure': 'the closure allocation size',
    'plat.allocArray': 'the array allocation size',
    'plat.sizeDelta': 'LEAN_OBJECT_SIZE_DELTA\'s value (unconditional)',
    'plat.usizeC': 'USize fields as size_t',
    'plat.ctorScalarSize': 'the constructor scalar size expression',
    'plat.ctorHeader': 'the static constructor header size',
    'plat.boxUsize': 'the USize instance (lean_box_usize)',
    'plat.allocRound': 'the constructor rounding (lean_alloc_small_object, mimalloc)',
    'plat.boxFloat': 'the Float instance (lean_box_float)',
    'plat.boxFloat32': 'the Float32 instance (lean_box_float32)',
    'gcd.export': 'gcdSkel, the scope (lean_nat_gcd)',
    'gcd.boxResult': 'GcdEv.boxResult',
    'gcd.retainOp': 'GcdEv.retainOp',
    'gcd.gcd': 'the scope (Big_gcd and its loop)',
    'gcd.loop': 'gcdLoop',
    'gcd.publishMoved': 'GcdEv.publishMoved, GcdActOp.adoptResMoved',
    'gcd.recipBase': 'GcdEv.recipBase',
    'gcd.recipTrunc': 'GcdEv.recipTrunc',
    'gcd.finish': 'GcdFin, GcdEv.finGuard',
    'gcd.retainNewton': 'GcdEv.retainNewton',
    'gcd.retireState': 'GcdEv.retireState, GcdActOp.freeState',
    'gcd.retainDiv': 'GcdEv.retainDiv',
    'gcd.dropQuot': 'GcdEv.retireResult, dropQuot',
    'gcd.initSlot0': 'GcdEv.initSlot0, GcdActOp.initSlot0',
    'gcd.initSlot0Store': 'GcdActOp.initSlot0 (a plain store: pend and marks kept)',
    'gcd.exit': 'GcdEv.retainResult and the final teardown',
    'gcd.adoptState': 'GcdEv.adoptState, GcdActOp.adoptState',
    'gcd.retainResult': 'GcdEv.retainResult',
    'gcd.oomBasecase': 'gcdFinOf (an abort site: divModBasecase)',
    'gcd.knuthShift': 'GcdBase.knuth',
    'gcd.basecase': 'GcdBase, gcdBasecase',
    'gcd.bitLen': 'gcdBitLen',
    'gcd.recip': 'gcdRecipEvs, gcdFinOf (the estimate)',
    'gcd.newtonFinish': 'gcdFinBranch',
    'gcd.divModNewton': 'gcdNewtonCore, gcdFinOf (the estimate)',
    'gcd.dispatch': 'gcdNewton',
    'gcd.euclid': 'gcdLoop',
    'gcd.bigNat': 'gcdBig',
    'gcd.outOfMemory': 'gcdFinOf (the abort)',
    'gcd.resOom': 'gcdFinOf (the abort)',
    'gcd.oomAdd': 'gcdFinOf (an abort site: add)',
    'gcd.oomAddCore': 'gcdFinOf (an abort site: add)',
    'gcd.oomShiftLeft': 'gcdFinOf (an abort site: shiftLeft, pow2)',
    'gcd.oomMulAddSmall': 'gcdFinOf (an abort site: mulAddSmall)',
    'gcd.oomMulBasecase': 'gcdFinOf (an abort site: mulBasecase)',
    'gcd.oomShiftDigits': 'gcdFinOf (an abort site: shiftDigits)',
    'gcd.oomMul1': 'gcdFinOf (an abort site: mul)',
    'gcd.oomMul2': 'gcdFinOf (an abort site: mul)',
    'gcd.oomMul3': 'gcdFinOf (an abort site: mul)',
    'gcd.oomDecl': 'gcdFinOf (the abort, noreturn)',
    'gcd.panicExit': 'gcdFinOf (the abort ends the process)',
    'gcd.oomPanic': 'gcdFinOf (the abort)',
    'gcd.allocSmall': 'gcdFinOf (the allocator panics: small objects)',
    'gcd.allocSmallCore': 'gcdFinOf (the allocator panics: mimalloc small objects)',
    'gcd.allocObject': 'gcdFinOf (the allocator panics: lean_alloc_memory, lean_alloc_object)',
    'gcd.delObject': 'GcdEv.retireState, GcdActOp.freeState (lean_del_object)',
    'gcd.ctorSet': 'GcdActOp.initSlot0 (lean_ctor_set)',
    'gcd.delLoop': 'GcdActOp.linkZero (the deletion loop)',
    'gcd.freeSarray': 'GcdActOp.freeZero (the scalar array freed)',
    'gcd.staleRead': 'the scope (release tests read the current count)',
    'gcd.nullLink': 'GcdActOp.linkZero',
    'gcd.setNext': 'GcdActOp.linkZero (plain stores: pend and marks kept)',
    'gcd.pushBack': 'GcdActOp.linkZero (plain stores: pend and marks kept)',
    'gcd.delCore': 'GcdActOp.freeFinal',
    'gcd.copyLoad': 'GcdPrivForm (the copy)',
    'gcd.zeroAlloc': 'GcdActOp.adoptLtZero',
    'gcd.copySlice': 'GcdPrivForm (the copy)',
    'gcd.extractEmpty': 'GcdPrivForm (the persistent empty destination)',
    'del.decRefCold': 'DelStepAt (the loop), DelsEdit.cursor (the local worklist)',
    'del.delCore': 'DelStepAt (the scan and free)',
    'del.delCoreOther': 'DelStepAt (the other kinds\' dispatch)',
    'del.dec': 'DelChildObs, DelStepAt (the child arms)',
    'del.pushBack': 'DelStepAt.finalST, DelStepAt.finalMT',
    'del.setNext': 'DelStepAt.finalST, DelStepAt.finalMT',
    'del.getRc': 'DelChildObs (the read)',
    'del.subRc': 'DelStepAt.plainLive',
    'del.neverFreed': 'DelStepAt.skip',
    'del.getNext': 'DelStepAt.pop',
    'del.popBack': 'DelStepAt.pop',
    'del.freeObject': 'DelStepAt.free',
    'del.freeSmall': 'DelStepAt.free',
    'del.isSt': 'DelChildObs (the assertion\'s load)',
    'rc.getRc': 'the `m_rc` premise (the reads on a drop\'s path)',
    'rc.setRc': 'the `m_rc` premise (the persistent marking\'s store of 0)',
    'rc.addRc': 'the `m_rc` premise (the add\'s read and write)',
    'rc.subRc': 'the `m_rc` premise (the subtract\'s read and write)',
    'rc.rcTests': 'the `m_rc` premise (the count tests\' reads)',
    'rc.isSt': 'the `m_rc` premise (no increment off 0: the single-threaded test)',
    'rc.hasRc': 'the `m_rc` premise (the persistent marking\'s guard)',
    'rc.sticky': 'the `m_rc` premise (the never-freed band)',
    'rc.unstuckMt': 'the `m_rc` premise (no increment off 0: the shared test)',
    'rc.neverFreed': 'Prim.decRefCold, DelStepAt.skip (the deciding read)',
    'rc.incDec': 'the `m_rc` premise (the increments\' and drops\' accesses)',
    'rc.incRefN': 'the `m_rc` premise (no increment off 0)',
    'rc.decRef': 'Prim.decRefLive, Prim.decRef (the skip at 0, its deciding read)',
    'rc.stHeader': 'the `m_rc` premise (header initialisation, outside it)',
    'rc.nonHeapHeader': 'the `m_rc` premise (a count of 0 at creation)',
    'rc.staticHeader': 'the `m_rc` premise (a count of 0 in a static object)',
    'rc.decRefKnown': 'the `m_rc` premise (the known-arity drop\'s accesses)',
    'rc.sarrayExclusive': 'the `m_rc` premise (the exclusivity assumption, outside it)',
    'rc.dec': 'DelStepAt.skip (the deletion\'s skip)',
    'rc.incHuge': 'the `m_rc` premise (no huge increment off 0)',
    'rc.decRefCold': 'Prim.decRefCold (the cold skip)',
    'rc.isUnshared': 'the `m_rc` premise (no marking off 0: the unshared test)',
    'rc.markPersistent': 'the `m_rc` premise (a count of 0 by promotion)',
    'rc.markMt': 'the `m_rc` premise (no marking off 0)',

    # The other rows' sites (`ROWS`): each pinned range a row cites, by the source
    # symbol at or around it.
    'box.lean_is_scalar': 'lean.h:375-377, lean_is_scalar (the row starting `box`)',
    'abi.toCType': 'EmitC.lean:31-44, Lean.Expr.toCType (the row starting `AbiVal`)',
    'scalar.lean_box_uint32': 'lean.h:3418-3474, lean_box_uint32 (the row starting scalar `LeanRepr` instances (`UInt8`)',
    'view.lean_ctor_set_tag': 'lean.h:907-910, lean_ctor_set_tag (the row starting `EncodesView`)',
    'view.set_next': 'object.cpp:317-322, set_next (the row starting `EncodesView`)',
    'view.dec': 'object.cpp:340-350, dec (the row starting `EncodesView`)',
    'objrepr.maxBytes': 'Basic.lean:50-72, maxBytes (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.lean_ctor_obj_cptr': 'lean.h:868-883, lean_ctor_obj_cptr (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.lean_ctor_set': 'lean.h:902-905, lean_ctor_set (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.lean_box': 'lean.h:376, lean_box (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.emitAllocCtor': 'EmitC.lean:586-587, emitAllocCtor (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.emitAllocCtor2': 'EmitC.lean:589-599, in emitAllocCtor (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.BigNat': 'Basic.lean:64-71, BigNat (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.toBigNat': 'BigRuntime.lean:150-159, toBigNat (the row starting object `LeanRepr` instances (`ByteArray`)',
    'objrepr.toBigInt': 'BigRuntime.lean:161-180, toBigInt (the row starting object `LeanRepr` instances (`ByteArray`)',
    'boxed.lean_box_uint64': 'lean.h:3440-3474, lean_box_uint64 (the row starting `BoxedBytes`)',
    'io.lean_io_mk_world': 'lean.h:3491-3522, lean_io_mk_world (the row starting the `LeanRepr` instances of `ST.Out` and `EST.Out`)',
    'io.paramsWithoutVoid': 'EmitC.lean:460-525, paramsWithoutVoid (the row starting the `LeanRepr` instances of `ST.Out` and `EST.Out`)',
    'borrow.addIncBeforeAux': 'ExplicitRC.lean:454-471, addIncBeforeAux (the row starting `BorrowKept`)',
    'borrow.withParams': 'ExplicitRC.lean:234, in withParams (the row starting `BorrowKept`)',
    'borrow.addDescendants': 'ExplicitRC.lean:286-362, addDescendants (the row starting `BorrowKept`)',
    'borrow.explicitRc': 'ExplicitRC.lean:570-572, in LetDecl.explicitRc (the row starting `BorrowKept`)',
    'borrow.useArgs': 'ExplicitRC.lean:316-332, useArgs (the row starting `BorrowKept`)',
    'alloc.lean_get_slot_idx': 'lean.h:531-532, in lean_get_slot_idx (the row starting `Outcome`)',
    'alloc.lean_alloc_ctor': 'lean.h:879, in lean_alloc_ctor (the row starting `Outcome`)',
    'alloc.LeanMaxCtorTag': 'lean.h:127, LeanMaxCtorTag (the row starting `Outcome`)',
    'alloc.LEAN_MAX_CTOR_NUM_OBJS': 'lean.h:142-143, LEAN_MAX_CTOR_NUM_OBJS (the row starting `Outcome`)',
    'sfield.lean_ctor_set_usize': 'lean.h:958-991, lean_ctor_set_usize (the row starting `ScalarKind` (`size`)',
    'sfield.lean_ctor_obj_cptr': 'lean.h:868-883, lean_ctor_obj_cptr (the row starting `ScalarKind` (`size`)',
    'sfield.ctorScalarSizeExpression': 'EmitC.lean:307-313, ctorScalarSizeExpression (the row starting `ScalarKind` (`size`)',
    'sfield.offsetExpression': 'EmitC.lean:529-536, offsetExpression (the row starting `ScalarKind` (`size`)',
    'sfield.emitSset': 'EmitC.lean:866-868, emitSset (the row starting `ScalarKind` (`size`)',
    'sfield.lowerLet': 'ToImpure.lean:198-205, in lowerLet (the row starting `ScalarKind` (`size`)',
    'sfield.fillCache': 'ToImpureType.lean:279-286, in fillCache (the row starting `ScalarKind` (`size`)',
    'sfield.emitAllocCtor': 'EmitC.lean:586-587, emitAllocCtor (the row starting `ScalarKind` (`size`)',
    'drop.lean_dec_ref_cold': 'object.cpp:478-483, in lean_dec_ref_cold (the row starting `AllocView.blocks`)',
    'drop.object': 'object.cpp:1113-1123, top level (the row starting `AllocView.blocks`)',
    'drop.lean_free_object': 'object.cpp:277-285, lean_free_object (the row starting `AllocView.blocks`)',
    'drop.get_next': 'object.cpp:287-338, get_next (the row starting `AllocView.blocks`)',
    'drop.dec': 'object.cpp:340-353, dec (the row starting `AllocView.blocks`)',
    'drop.lean_del_core_other': 'object.cpp:386-431, lean_del_core_other (the row starting `AllocView.blocks`)',
    'drop.lean_del_core': 'object.cpp:433-444, lean_del_core (the row starting `AllocView.blocks`)',
    'drop.lean_dec_ref_cold2': 'object.cpp:469-485, lean_dec_ref_cold (the row starting `AllocView.blocks`)',
    'drop.lean_copy_sarray': 'object.cpp:2249-2269, lean_copy_sarray (the row starting `AllocView.blocks`)',
    'drop.lean_copy_string': 'object.cpp:1768-1782, lean_copy_string (the row starting `AllocView.blocks`)',
    'drop.lean_copy_expand_array': 'object.cpp:2424-2456, lean_copy_expand_array (the row starting `AllocView.blocks`)',
    'drop.object2': 'object.cpp:1113-1134, top level (the row starting `AllocView.blocks`)',
    'drop.lean_free_small_object': 'lean.h:608-617, lean_free_small_object (the row starting `AllocView.blocks`)',
    'drop.lean_dec_ref': 'lean.h:749-755, lean_dec_ref (the row starting `AllocView.blocks`)',
    'drop.lean_ensure_exclusive_array': 'lean.h:1168-1171, lean_ensure_exclusive_array (the row starting `AllocView.blocks`)',
    'drop.lean_sarray_ensure_exclusive': 'lean.h:1297-1303, lean_sarray_ensure_exclusive (the row starting `AllocView.blocks`)',
    'drop.lean_string_ensure_exclusive': 'lean.h:1618-1621, lean_string_ensure_exclusive (the row starting `AllocView.blocks`)',
    'big.recip': 'Div.lean:232-240, recip (the row starting `bigHdr`)',
    'big.divModNewton': 'Div.lean:292-299, divModNewton (the row starting `bigHdr`)',
    'big.bigUSizeToNat': 'BigRuntime.lean:439-595, bigUSizeToNat (the row starting `bigHdr`)',
    'big.lean_bignum_panic_out_of_memory': 'object.cpp:1428-1514, lean_bignum_panic_out_of_memory (the row starting `bigHdr`)',
    'big.lean_usize_to_nat': 'lean.h:1873-1878, lean_usize_to_nat (the row starting `bigHdr`)',
    'big.lean_nat_add': 'lean.h:1896-1901, lean_nat_add (the row starting `bigHdr`)',
    'big.lean_nat_dec_eq': 'lean.h:1982-1984, lean_nat_dec_eq (the row starting `bigHdr`)',
    'big.lean_int64_to_int': 'lean.h:2118-2123, lean_int64_to_int (the row starting `bigHdr`)',
    'big.LEAN_MAX_SMALL_NAT': 'lean.h:1853-1872, in LEAN_MAX_SMALL_NAT (the row starting `bigHdr`)',
    'big.LEAN_MIN_SMALL_INT': 'lean.h:2089-2107, in LEAN_MIN_SMALL_INT (the row starting `bigHdr`)',
    'bigsmall.natToDecimal': 'BigRuntime.lean:453-555, natToDecimal (the row starting `NatBigUnPre`)',
    'bigsmall.lean_cstr_to_nat': 'object.cpp:1455-1457, lean_cstr_to_nat (the row starting `NatBigUnPre`)',
    'bigsmall.lean_cstr_to_int': 'object.cpp:1504-1506, lean_cstr_to_int (the row starting `NatBigUnPre`)',
    'bigsmall.lean_bignum_panic_invalid_numeral': 'object.cpp:1446-1453, lean_bignum_panic_invalid_numeral (the row starting `NatBigUnPre`)',
    'bigsmall.lean_nat_succ': 'lean.h:1889-1894, lean_nat_succ (the row starting `NatBigUnPre`)',
    'bigsmall.lean_nat_land': 'lean.h:2018-2040, lean_nat_land (the row starting `NatBigUnPre`)',
    'bigsmall.lean_nat_shiftl': 'lean.h:2055-2083, lean_nat_shiftl (the row starting `NatBigUnPre`)',
    'bigsmall.lean_int_neg': 'lean.h:2153-2159, lean_int_neg (the row starting `NatBigUnPre`)',
    'bigsmall.lean_scalar_to_int64': 'lean.h:2125-2131, lean_scalar_to_int64 (the row starting `NatBigUnPre`)',
    'bigsmall.lean_alloc_string': 'lean.h:1579-1586, lean_alloc_string (the row starting `NatBigUnPre`)',
    'bigother.bigSizeTToInt': 'BigRuntime.lean:456-476, bigSizeTToInt (the row starting `NatOverflowMul`)',
    'bigother.natOverflowMul': 'BigRuntime.lean:492-499, natOverflowMul (the row starting `NatOverflowMul`)',
    'bigother.natPowMod': 'BigRuntime.lean:531-552, natPowMod (the row starting `NatOverflowMul`)',
    'bigother.intDivExact': 'BigRuntime.lean:570-571, intDivExact (the row starting `NatOverflowMul`)',
    'bigother.intNonneg': 'BigRuntime.lean:593-594, intNonneg (the row starting `NatOverflowMul`)',
    'bigother.lean_nat_big_hash': 'object.cpp:1478-1502, lean_nat_big_hash (the row starting `NatOverflowMul`)',
    'bigother.lean_big_int_to_int': 'object.cpp:1508-1510, lean_big_int_to_int (the row starting `NatOverflowMul`)',
    'bigother.lean_nat_mul': 'lean.h:1916-1930, lean_nat_mul (the row starting `NatOverflowMul`)',
    'bigother.lean_nat_div_exact': 'lean.h:1946-1957, lean_nat_div_exact (the row starting `NatOverflowMul`)',
    'bigother.lean_nat_hash': 'lean.h:2053, lean_nat_hash (the row starting `NatOverflowMul`)',
    'bigother.lean_int_to_int': 'lean.h:2109-2116, lean_int_to_int (the row starting `NatOverflowMul`)',
    'bigother.lean_nat_to_int': 'lean.h:2141-2151, lean_nat_to_int (the row starting `NatOverflowMul`)',
    'bigother.lean_int_div_exact': 'lean.h:2216-2238, lean_int_div_exact (the row starting `NatOverflowMul`)',
    'bigother.lean_int_to_nat': 'lean.h:2368-2375, lean_int_to_nat (the row starting `NatOverflowMul`)',
    'bigother.lean_int_dec_nonneg': 'lean.h:2392-2397, lean_int_dec_nonneg (the row starting `NatOverflowMul`)',
    'bigother.lean_uint64_mix_hash': 'lean.h:2608-2617, lean_uint64_mix_hash (the row starting `NatOverflowMul`)',
    'apply.lean_mark_mt': 'object.cpp:687-745, in lean_mark_mt (the row starting `ObjBody.mapFields`)',
    'apply.fix_args': 'apply.cpp:14-38, fix_args (the row starting `ObjBody.mapFields`)',
    'apply.apply_oversat': 'apply.cpp:125-143, apply_oversat (the row starting `ObjBody.mapFields`)',
    'apply.lean_apply_m': 'apply.cpp:752-773, lean_apply_m (the row starting `ObjBody.mapFields`)',
    'apply.lean_apply_n': 'apply.cpp:775-796, lean_apply_n (the row starting `ObjBody.mapFields`)',
    'apply.toCString': 'EmitC.lean:163-166, Arg.toCString (the row starting `ObjBody.mapFields`)',
    'apply.emitErased': 'EmitC.lean:726-728, emitErased (the row starting `ObjBody.mapFields`)',
    'apply.lean_alloc_closure': 'lean.h:999-1008, lean_alloc_closure (the row starting `ObjBody.mapFields`)',
    'apply.lean_thunk_get': 'lean.h:1744-1748, lean_thunk_get (the row starting `ObjBody.mapFields`)',
    'apply.lean_task_map': 'lean.h:1798, in lean_task_map (the row starting `ObjBody.mapFields`)',
    'apply.lean_task_get': 'object.cpp:1293-1295, lean_task_get (the row starting `ObjBody.mapFields`)',
    'call.lean_st_ref_put': 'io.cpp:1576-1585, lean_st_ref_put (the row starting `argRefs`)',
    'call.lean_st_ref_put2': 'io.cpp:1587-1591, in lean_st_ref_put (the row starting `argRefs`)',
    'call.lean_st_ref_put3': 'io.cpp:1581, in lean_st_ref_put (the row starting `argRefs`)',
    'call.lean_st_ref_swap': 'io.cpp:1598, in lean_st_ref_swap (the row starting `argRefs`)',
    'call.lean_runtime_mark_multi_threaded': 'io.cpp:1694, in lean_runtime_mark_multi_threaded (the row starting `argRefs`)',
    'call.lean_thunk_get_core': 'object.cpp:570, in lean_thunk_get_core (the row starting `argRefs`)',
    'call.lean_thunk_get_core2': 'object.cpp:550-584, lean_thunk_get_core (the row starting `argRefs`)',
    'call.lean_thunk_get_core3': 'object.cpp:569, in lean_thunk_get_core (the row starting `argRefs`)',
    'call.mark_mt_fn': 'object.cpp:676, in mark_mt_fn (the row starting `argRefs`)',
    'call.free_task': 'object.cpp:953, in free_task (the row starting `argRefs`)',
    'call.lean_promise_resolve': 'object.cpp:1401, in lean_promise_resolve (the row starting `argRefs`)',
    'call.alloc_task': 'object.cpp:1237, in alloc_task (the row starting `argRefs`)',
    'call.task_bind_fn1': 'object.cpp:1334, in task_bind_fn1 (the row starting `argRefs`)',
    'call.lean_mark_mt': 'object.cpp:692-697, in lean_mark_mt (the row starting `argRefs`)',
    'call.lean_mark_mt2': 'object.cpp:685, in lean_mark_mt (the row starting `argRefs`)',
    'call.ref_maybe_mt': 'io.cpp:1529-1612, ref_maybe_mt (the row starting `argRefs`)',
    'rpriv.lean_thunk_get_core': 'object.cpp:569, in lean_thunk_get_core (the row starting `ResultPrivate`)',
    'rpriv.lean_mark_mt': 'object.cpp:685, in lean_mark_mt (the row starting `ResultPrivate`)',
    'ilift.lean_main': 'shell.cpp:358, in lean_main (the row starting `ILiftsP`)',
    'ilift.lean_st_ref_swap': 'io.cpp:1594-1611, lean_st_ref_swap (the row starting `ILiftsP`)',
    'ilift.lean_st_ref_take': 'io.cpp:1556-1611, lean_st_ref_take (the row starting `ILiftsP`)',
    'aprim.lean_alloc_object': 'object.cpp:366-373, lean_alloc_object (the row starting `ApplyPrim`)',
    'aprim.fix_args': 'apply.cpp:13-37, fix_args (the row starting `ApplyPrim`)',
    'backing.lean_alloc_array': 'lean.h:1051, in lean_alloc_array (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_sarray': 'lean.h:1262, in lean_alloc_sarray (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_string': 'lean.h:1583, in lean_alloc_string (the row starting `GState.BackingKept`)',
    'backing.compact': 'compact.cpp:275, top level (the row starting `GState.BackingKept`)',
    'backing.compact2': 'compact.cpp:287, top level (the row starting `GState.BackingKept`)',
    'backing.compact3': 'compact.cpp:325, top level (the row starting `GState.BackingKept`)',
    'backing.mk_pair': 'sharecommon.cpp:210, in mk_pair (the row starting `GState.BackingKept`)',
    'backing.lean_array_byte_size': 'lean.h:1056-1058, lean_array_byte_size (the row starting `GState.BackingKept`)',
    'backing.lean_sarray_byte_size': 'lean.h:1270-1272, lean_sarray_byte_size (the row starting `GState.BackingKept`)',
    'backing.lean_string_byte_size': 'lean.h:1589, lean_string_byte_size (the row starting `GState.BackingKept`)',
    'backing.lean_set_st_header': 'lean.h:834-842, lean_set_st_header (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_ctor': 'lean.h:881, in lean_alloc_ctor (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_closure': 'lean.h:1003, in lean_alloc_closure (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_array2': 'lean.h:1049, in lean_alloc_array (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_sarray2': 'lean.h:1260, in lean_alloc_sarray (the row starting `GState.BackingKept`)',
    'backing.lean_alloc_string2': 'lean.h:1581, in lean_alloc_string (the row starting `GState.BackingKept`)',
    'backing.lean_set_non_heap_header': 'lean.h:844-859, lean_set_non_heap_header and its _for_big (the row starting `GState.BackingKept`)',
    'kind.lean_set_st_header': 'lean.h:836, in lean_set_st_header (the row starting `ThunkLife`)',
    'kind.lean_set_non_heap_header': 'lean.h:851, in lean_set_non_heap_header (the row starting `ThunkLife`)',
    'kind.lean_set_task_header': 'object.cpp:1231, in lean_set_task_header (the row starting `ThunkLife`)',
    'kind.lean_ctor_set_tag': 'lean.h:907-910, lean_ctor_set_tag (the row starting `ThunkLife`)',
    'kind.emitReset': 'EmitC.lean:621, in emitReset (the row starting `ThunkLife`)',
    'kind.emitSetTag': 'EmitC.lean:855, in emitSetTag (the row starting `ThunkLife`)',
    'kind.mayReuse': 'ResetReuse.lean:70-76, mayReuse (the row starting `ThunkLife`)',
    'kind.lean_set_st_header2': 'lean.h:837, in lean_set_st_header (the row starting `ThunkLife`)',
    'kind.lean_set_non_heap_header2': 'lean.h:852, in lean_set_non_heap_header (the row starting `ThunkLife`)',
    'kind.lean_set_task_header2': 'object.cpp:1232, in lean_set_task_header (the row starting `ThunkLife`)',
    'kind.lean_mark_linear_core': 'lean.h:826-829, lean_mark_linear_core (the row starting `ThunkLife`)',
    'kind.lean_array_mark_linear_core': 'lean.h:1084-1087, lean_array_mark_linear_core (the row starting `ThunkLife`)',
    'kind.lean_sarray_mark_linear_core': 'lean.h:1287-1290, lean_sarray_mark_linear_core (the row starting `ThunkLife`)',
    'kind.lean_string_mark_linear_core': 'lean.h:1608-1611, lean_string_mark_linear_core (the row starting `ThunkLife`)',
    'kind.lean_alloc_small_object': 'lean.h:553, in lean_alloc_small_object (the row starting `ThunkLife`)',
    'kind.lean_set_st_header3': 'lean.h:840, in lean_set_st_header (the row starting `ThunkLife`)',
    'kind.lean_set_non_heap_header3': 'lean.h:853, in lean_set_non_heap_header (the row starting `ThunkLife`)',
    'kind.lean_alloc_object': 'object.cpp:372, in lean_alloc_object (the row starting `ThunkLife`)',
    'kind.lean_set_task_header3': 'object.cpp:1233, in lean_set_task_header (the row starting `ThunkLife`)',
    'kind.lean_alloc_small_object_core': 'mimalloc.cpp:39-51, lean_alloc_small_object_core (the row starting `ThunkLife`)',
    'kind.set_next': 'object.cpp:317-327, set_next (the row starting `ThunkLife`)',
    'kind.string_ensure_capacity': 'object.cpp:1663-1676, string_ensure_capacity (the row starting `ThunkLife`)',
    'kind.lean_sarray_ensure_capacity': 'object.cpp:2273-2281, lean_sarray_ensure_capacity (the row starting `ThunkLife`)',
    'kind.lean_array_set_size': 'lean.h:1067, in lean_array_set_size (the row starting `ThunkLife`)',
    'kind.lean_array_pop': 'lean.h:1214, in lean_array_pop (the row starting `ThunkLife`)',
    'kind.lean_sarray_set_size': 'lean.h:1280, in lean_sarray_set_size (the row starting `ThunkLife`)',
    'kind.lean_string_push': 'lean.h:1662-1663, in lean_string_push (the row starting `ThunkLife`)',
    'kind.lean_string_append': 'object.cpp:1810-1811, in lean_string_append (the row starting `ThunkLife`)',
    'kind.lean_byte_array_push': 'object.cpp:2312-2315, in lean_byte_array_push (the row starting `ThunkLife`)',
    'kind.lean_byte_array_copy_slice': 'object.cpp:2348, in lean_byte_array_copy_slice (the row starting `ThunkLife`)',
    'kind.lean_float_array_push': 'object.cpp:2392-2395, in lean_float_array_push (the row starting `ThunkLife`)',
    'kind.lean_array_push': 'object.cpp:2469-2472, in lean_array_push (the row starting `ThunkLife`)',
    'kind.lean_alloc_closure': 'lean.h:1004-1006, in lean_alloc_closure (the row starting `ThunkLife`)',
    'kind.compact': 'compact.cpp:581-595, top level (the row starting `ThunkLife`)',
    'kind.lean_compacted_region_read': 'module.cpp:627-639, in lean_compacted_region_read (the row starting `ThunkLife`)',
    'kind.alloc_task': 'object.cpp:1240, in alloc_task (the row starting `ThunkLife`)',
    'kind.alloc_task2': 'object.cpp:1250, in alloc_task (the row starting `ThunkLife`)',
    'kind.lean_promise_new': 'object.cpp:1390, in lean_promise_new (the row starting `ThunkLife`)',
    'kind.free_task': 'object.cpp:960-961, in free_task (the row starting `ThunkLife`)',
    'kind.lean_runtime_deep_copy': 'io.cpp:1721, in lean_runtime_deep_copy (the row starting `ThunkLife`)',
    'kind.lean_runtime_deep_copy2': 'io.cpp:1704-1851, lean_runtime_deep_copy (the row starting `ThunkLife`)',
    'kind.lean_thunk_get_core': 'object.cpp:551, in lean_thunk_get_core (the row starting `ThunkLife`)',
    'kind.lean_thunk_get_core2': 'object.cpp:573, in lean_thunk_get_core (the row starting `ThunkLife`)',
    'kind.lean_runtime_deep_copy3': 'io.cpp:1804, in lean_runtime_deep_copy (the row starting `ThunkLife`)',
    'kind.compact2': 'compact.cpp:332-355, top level (the row starting `ThunkLife`)',
    'kind.compact3': 'compact.cpp:541-554, top level (the row starting `ThunkLife`)',
    'kind.lean_st_mk_ref': 'io.cpp:1507-1516, lean_st_mk_ref (the row starting `ThunkLife`)',
    'kind.lean_st_ref_get': 'io.cpp:1531-1610, lean_st_ref_get (the row starting `ThunkLife`)',
    'kind.lean_set_external_data': 'lean.h:1838-1845, lean_set_external_data (the row starting `ThunkLife`)',
    'tclaim.lean_thunk_get_core': 'object.cpp:569, in lean_thunk_get_core (the row starting `RunState.thunkClaim`)',
    'force.lean_thunk_get_core': 'object.cpp:550-584, lean_thunk_get_core (the row starting `Unshared`)',
    'force.lean_thunk_get': 'lean.h:1744-1748, lean_thunk_get (the row starting `Unshared`)',
    'force.lean_thunk_get_own': 'lean.h:1751-1755, lean_thunk_get_own (the row starting `Unshared`)',
    'force.lean_io_wait': 'io.cpp:1667-1669, lean_io_wait (the row starting `Unshared`)',
    'force.lean_task_get_own': 'lean.h:1800-1805, lean_task_get_own (the row starting `Unshared`)',
    'force.is_unshared': 'object.cpp:545-584, is_unshared (the row starting `Unshared`)',
    'force.lean_task_get': 'object.cpp:1293-1295, lean_task_get (the row starting `Unshared`)',
    'force.lean_mk_thunk': 'lean.h:1725-1755, lean_mk_thunk (the row starting `Unshared`)',
    'force.lean_task_get_own2': 'lean.h:1798-1805, lean_task_get_own (the row starting `Unshared`)',
    'ledger.lean_mark_mt': 'object.cpp:695-697, in lean_mark_mt (the row starting `InFlight` (`target`)',
    'headroom.LEAN_RC_INC_MAX': 'lean.h:699-716, LEAN_RC_INC_MAX (the row starting `Headroom`)',
    'headroom.lean_is_unstuck_mt': 'lean.h:686-688, lean_is_unstuck_mt (the row starting `Headroom`)',
    'headroom.lean_inc_ref_n': 'lean.h:733, in lean_inc_ref_n (the row starting `Headroom`)',
    'mark.lean_main': 'shell.cpp:358, in lean_main (the row starting `isUnshared`)',
    'mark.libleanshared': 'stdlib.make.in:141-183, the libleanshared rule (the row starting `isUnshared`)',
    'mark.lean_run_main': 'thread.cpp:181-185, lean_run_main (the row starting `isUnshared`)',
    'mark.is_unshared': 'object.cpp:544-547, is_unshared (the row starting `isUnshared`)',
    'mark.mark_persistent_fn': 'object.cpp:589-746, mark_persistent_fn to lean_mark_mt (the row starting `isUnshared`)',
    'stale.lean_inc_ref_n': 'lean.h:722-740, lean_inc_ref_n (the row starting `staleTo`)',
    'stale.lean_dec_ref_cold': 'object.cpp:469-485, lean_dec_ref_cold (the row starting `staleTo`)',
    'gstate.lean_mark_mt': 'object.cpp:681-745, lean_mark_mt (the row starting `GState` (`V`)',
    'gstate.lean_mark_mt2': 'object.cpp:685, in lean_mark_mt (the row starting `GState` (`V`)',
    'gstate.lean_obj_once_cold': 'object.cpp:2601-2602, in lean_obj_once_cold (the row starting `GState` (`V`)',
    'gstate.lean_dec_ref_cold': 'object.cpp:469-484, lean_dec_ref_cold (the row starting `GState` (`V`)',
    'gstate.lean_dynlib_load': 'dynlib.cpp:70-86, lean_dynlib_load (the row starting `GState` (`V`)',
    'gstate.lean_string_push': 'lean.h:1642-1663, in lean_string_push (the row starting `GState` (`V`)',
    'gstate.lean_alloc_small_object_core': 'mimalloc.cpp:39-50, lean_alloc_small_object_core (the row starting `GState` (`V`)',
    'gstate.lean_alloc_memory': 'object.cpp:354-380, lean_alloc_memory (the row starting `GState` (`V`)',
    'gstate.lean_alloc_small_object': 'lean.h:541-562, lean_alloc_small_object (the row starting `GState` (`V`)',
    'gstate.alloc_task': 'object.cpp:1247-1267, alloc_task (the row starting `GState` (`V`)',
    'gstate.lean_del_core_other': 'object.cpp:386-484, lean_del_core_other (the row starting `GState` (`V`)',
    'gstate.lean_thunk_get_core': 'object.cpp:550-584, lean_thunk_get_core (the row starting `GState` (`V`)',
    'gstate.lean_st_ref_swap': 'io.cpp:1594-1611, lean_st_ref_swap (the row starting `GState` (`V`)',
    'gstate.lean_st_ref_take': 'io.cpp:1556-1611, lean_st_ref_take (the row starting `GState` (`V`)',
    'gstate.lean_st_ref_get': 'io.cpp:1531-1546, lean_st_ref_get (the row starting `GState` (`V`)',
    'gstate.lean_st_ref_get2': 'io.cpp:1548-1553, in lean_st_ref_get (the row starting `GState` (`V`)',
    'gstate.compact': 'compact.cpp:340-347, top level (the row starting `GState` (`V`)',
    'gstate.cancel_tk_is_set': 'interrupt.cpp:98-101, cancel_tk_is_set (the row starting `GState` (`V`)',
    'gstate.ref_maybe_mt': 'io.cpp:1529-1555, ref_maybe_mt (the row starting `GState` (`V`)',
    'gstate.lean_is_unstuck_mt': 'lean.h:686-688, lean_is_unstuck_mt (the row starting `GState` (`V`)',
    'gstate.lean_inc_ref_n': 'lean.h:733, in lean_inc_ref_n (the row starting `GState` (`V`)',
    'gstate._Atomic': 'lean.h:667-676, in _Atomic (the row starting `GState` (`V`)',
    'gstate.dec': 'object.cpp:340-350, dec (the row starting `GState` (`V`)',
    'incadj.lean_is_unstuck_mt': 'lean.h:686-689, lean_is_unstuck_mt (the row starting `IncAdjust`)',
    'incadj.lean_inc_ref_n': 'lean.h:722-740, lean_inc_ref_n (the row starting `IncAdjust`)',
    'incadj.lean_inc_ref': 'lean.h:742-744, lean_inc_ref (the row starting `IncAdjust`)',
    'incadj.lean_inc_ref_huge_n': 'object.cpp:459-464, in lean_inc_ref_huge_n (the row starting `IncAdjust`)',
    'incland.lean_inc_ref_n': 'lean.h:722-740, lean_inc_ref_n (the row starting `IncLand`)',
    'incland.lean_is_unstuck_mt': 'lean.h:686-688, lean_is_unstuck_mt (the row starting `IncLand`)',
    'incland.lean_inc_ref_n2': 'lean.h:733, in lean_inc_ref_n (the row starting `IncLand`)',
    'split.lean_is_unstuck_mt': 'lean.h:686-688, lean_is_unstuck_mt (the row starting `GState.SharedLive`)',
    'split.lean_inc_ref_n': 'lean.h:722-740, lean_inc_ref_n (the row starting `GState.SharedLive`)',
    'split.lean_copy_expand_array': 'object.cpp:2440-2443, in lean_copy_expand_array (the row starting `GState.SharedLive`)',
    'split.lean_mk_array': 'object.cpp:2410, in lean_mk_array (the row starting `GState.SharedLive`)',
    'fixed.lean_st_ref_get': 'io.cpp:1531-1545, lean_st_ref_get (the row starting `ObjBody.fixed`)',
    'fixed.lean_copy_expand_array': 'object.cpp:2440-2443, in lean_copy_expand_array (the row starting `ObjBody.fixed`)',
    'fixed.lean_mk_array': 'object.cpp:2410-2420, in lean_mk_array (the row starting `ObjBody.fixed`)',
    'fixed.dec': 'object.cpp:340-350, dec (the row starting `ObjBody.fixed`)',
    'fixed.lean_del_core_other': 'object.cpp:386-439, lean_del_core_other (the row starting `ObjBody.fixed`)',
    'park.lean_alloc_array': 'lean.h:1047-1052, lean_alloc_array (the row starting `GState.callPark`)',
    'park.lean_copy_expand_array': 'object.cpp:2431, in lean_copy_expand_array (the row starting `GState.callPark`)',
    'park.lean_copy_expand_array2': 'object.cpp:2430, in lean_copy_expand_array (the row starting `GState.callPark`)',
    'park.lean_mk_empty_array_with_capacity': 'lean.h:1108-1111, lean_mk_empty_array_with_capacity (the row starting `GState.callPark`)',
    'park.lean_st_ref_get': 'io.cpp:1548-1553, in lean_st_ref_get (the row starting `GState.callPark`)',
    'park.lean_mk_array': 'object.cpp:2410, in lean_mk_array (the row starting `GState.callPark`)',
    'park.lean_alloc_array2': 'lean.h:1049, in lean_alloc_array (the row starting `GState.callPark`)',
    'park.lean_set_st_header': 'lean.h:834-837, lean_set_st_header (the row starting `GState.callPark`)',
    'park.lean_copy_expand_array3': 'object.cpp:2425-2431, in lean_copy_expand_array (the row starting `GState.callPark`)',
    'callw.lean_alloc_array': 'lean.h:1047-1053, lean_alloc_array (the row starting `GState.callW`)',
    'callw.lean_mk_array': 'object.cpp:2410, in lean_mk_array (the row starting `GState.callW`)',
    'callw.lean_copy_expand_array': 'object.cpp:2430, in lean_copy_expand_array (the row starting `GState.callW`)',
    'callw.lean_array_push': 'object.cpp:2464, in lean_array_push (the row starting `GState.callW`)',
    'callw.lean_array_push2': 'object.cpp:2466, in lean_array_push (the row starting `GState.callW`)',
    'callw.lean_copy_expand_array_nonlinear': 'object.cpp:2455, in lean_copy_expand_array_nonlinear (the row starting `GState.callW`)',
    'callw.lean_ensure_exclusive_array': 'lean.h:1168-1171, lean_ensure_exclusive_array (the row starting `GState.callW`)',
    'callw.lean_copy_expand_array2': 'object.cpp:2425-2430, in lean_copy_expand_array (the row starting `GState.callW`)',
    'callw.lean_array_push3': 'object.cpp:2460-2462, in lean_array_push (the row starting `GState.callW`)',
    'callw.lean_array_push4': 'object.cpp:2469-2472, in lean_array_push (the row starting `GState.callW`)',
    'callw.lean_copy_expand_array3': 'object.cpp:2431, in lean_copy_expand_array (the row starting `GState.callW`)',
    'callw.lean_copy_expand_array4': 'object.cpp:2435, in lean_copy_expand_array (the row starting `GState.callW`)',
    'callw.lean_mk_array2': 'object.cpp:2402-2422, lean_mk_array (the row starting `GState.callW`)',
    'callw.lean_copy_expand_array5': 'object.cpp:2424-2446, lean_copy_expand_array (the row starting `GState.callW`)',
    'access.lean_copy_expand_array': 'object.cpp:2424-2446, lean_copy_expand_array (the row starting `AccessibleS`)',
    'laid.lean_string_push': 'lean.h:1642-1663, in lean_string_push (the row starting `RunState.Laid`)',
    'laid.set_next': 'object.cpp:317-327, set_next (the row starting `RunState.Laid`)',
    'markret.lean_mark_persistent': 'object.cpp:604-666, in lean_mark_persistent (the row starting `MarkLocal`)',
    'markret.lean_mark_mt': 'object.cpp:687-745, in lean_mark_mt (the row starting `MarkLocal`)',
    'temp.lean_inc_ref_n': 'lean.h:722-740, lean_inc_ref_n (the row starting `TempEv` (`inc`)',
    'temp.lean_is_unstuck_mt': 'lean.h:686-688, lean_is_unstuck_mt (the row starting `TempEv` (`inc`)',
    'temp.lean_inc_ref_n2': 'lean.h:733, in lean_inc_ref_n (the row starting `TempEv` (`inc`)',
    'temp.lean_inc_ref_n3': 'lean.h:733-739, in lean_inc_ref_n (the row starting `TempEv` (`inc`)',
    'temp.lean_dec_ref_cold': 'object.cpp:469-476, lean_dec_ref_cold (the row starting `TempEv` (`inc`)',
    'temp.lean_mk_array': 'object.cpp:2402-2422, lean_mk_array (the row starting `TempEv` (`inc`)',
    'temp.lean_copy_expand_array': 'object.cpp:2439-2445, in lean_copy_expand_array (the row starting `TempEv` (`inc`)',
    'temp.lean_array_push': 'object.cpp:2465-2466, in lean_array_push (the row starting `TempEv` (`inc`)',
    'temp.lean_ensure_exclusive_array': 'lean.h:1168-1171, lean_ensure_exclusive_array (the row starting `TempEv` (`inc`)',
    'temp.lean_bignum_panic_out_of_memory': 'object.cpp:1427-1544, lean_bignum_panic_out_of_memory (the row starting `TempEv` (`inc`)',
    'temp.chunksLoop': 'Basic.lean:681-690, chunksLoop (the row starting `TempEv` (`inc`)',
    'temp.renderDecimal': 'Basic.lean:693-699, renderDecimal (the row starting `TempEv` (`inc`)',
    'temp.ofDigitsDC': 'Div.lean:424, in ofDigitsDC (the row starting `TempEv` (`inc`)',
    'temp.parsePows': 'Div.lean:394-400, parsePows (the row starting `TempEv` (`inc`)',
    'temp.natToDecimal': 'BigRuntime.lean:453-454, natToDecimal (the row starting `TempEv` (`inc`)',
    'temp.decimalSplitDigits': 'Div.lean:348, decimalSplitDigits (the row starting `TempEv` (`inc`)',
    'temp.toDecimal': 'Div.lean:381, in toDecimal (the row starting `TempEv` (`inc`)',
    'temp.toDecimal2': 'Div.lean:382-383, in toDecimal (the row starting `TempEv` (`inc`)',
    'temp.chunksRec': 'Div.lean:369-377, chunksRec (the row starting `TempEv` (`inc`)',
    'temp.chunksPadded': 'Div.lean:359-362, chunksPadded (the row starting `TempEv` (`inc`)',
    'temp.decimalPows': 'Div.lean:351-356, decimalPows (the row starting `TempEv` (`inc`)',
    'temp.lean_mk_array2': 'object.cpp:2413-2415, in lean_mk_array (the row starting `TempEv` (`inc`)',
    'rel.lean_dec_ref_cold': 'object.cpp:469-476, lean_dec_ref_cold (the row starting `RelAct` (`check`)',
    'delact.lean_dec_ref_cold': 'object.cpp:469-484, lean_dec_ref_cold (the row starting `DelReader`)',
    'delact.lean_del_core': 'object.cpp:433-442, lean_del_core (the row starting `DelReader`)',
    'delact.lean_del_core_other': 'object.cpp:386-431, lean_del_core_other (the row starting `DelReader`)',
    'delact.dec': 'object.cpp:340-353, dec (the row starting `DelReader`)',
    'delact.lean_internal_sub_rc': 'lean.h:433-442, lean_internal_sub_rc (the row starting `DelReader`)',
    'delact.push_back': 'object.cpp:329-332, push_back (the row starting `DelReader`)',
    'delact.set_next': 'object.cpp:299-328, set_next (the row starting `DelReader`)',
    'delact.dec2': 'object.cpp:347, in dec (the row starting `DelReader`)',
    'delact.dec3': 'object.cpp:349, in dec (the row starting `DelReader`)',
    'delact.dec4': 'object.cpp:347-348, in dec (the row starting `DelReader`)',
    'delact.lean_is_never_freed': 'lean.h:694-697, lean_is_never_freed (the row starting `DelReader`)',
    'delact.lean_del_core2': 'object.cpp:437-439, in lean_del_core (the row starting `DelReader`)',
    'delact.lean_dealloc': 'object.cpp:269-285, lean_dealloc (the row starting `DelReader`)',
    'delact.lean_free_small_object': 'lean.h:608-617, lean_free_small_object (the row starting `DelReader`)',
    'delact.pop_back': 'object.cpp:334-338, pop_back (the row starting `DelReader`)',
    'delact.get_next': 'object.cpp:287-297, get_next (the row starting `DelReader`)',
    'delact.lean_dec_ref_cold2': 'object.cpp:480-481, in lean_dec_ref_cold (the row starting `DelReader`)',
    'delact.lean_internal_get_rc': 'lean.h:393-403, lean_internal_get_rc (the row starting `DelReader`)',
    'delact.lean_del_core_other2': 'object.cpp:417-426, in lean_del_core_other (the row starting `DelReader`)',
    'dels.lean_dec_ref_cold': 'object.cpp:478, in lean_dec_ref_cold (the row starting `DelsEdit` (`keep`)',
    'dels.lean_dec_ref_cold2': 'object.cpp:469-484, lean_dec_ref_cold (the row starting `DelsEdit` (`keep`)',
    'actor.lean_inc_ref_n': 'lean.h:722-740, lean_inc_ref_n (the row starting `ActorWitness.ActorId`)',
    'episode.lean_inc_ref_n': 'lean.h:733-739, in lean_inc_ref_n (the row starting `EpisodeReplay.Context`)',
    'gcdrow.lean_nat_gcd': 'BigRuntime.c:10330-10435, lean_nat_gcd (the row starting `gcdBitLen`)',
    'gcdrow.l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_gcd_spec__0___redArg': 'Div.c:2894-3011, l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_gcd_spec__0___redArg (the row starting `gcdBitLen`)',
    'gcdrow.l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_gcd_spec__0___redArg2': 'Div.c:2952-2954, in l___private_Init_While_0__repeatM_erased___at___00Lean_Runtime_Big_gcd_spec__0___redArg (the row starting `gcdBitLen`)',
    'gcdrow.lean_bignum_panic_out_of_memory': 'object.cpp:1442-1444, lean_bignum_panic_out_of_memory (the row starting `gcdBitLen`)',
    'gcdrow.lean_internal_panic': 'object.cpp:95-103, lean_internal_panic (the row starting `gcdBitLen`)',
    'gcdrow.lean_internal_sub_rc': 'lean.h:460, in lean_internal_sub_rc (the row starting `gcdBitLen`)',
    'gcdrow.lean_alloc_small_object': 'lean.h:541-562, lean_alloc_small_object (the row starting `gcdBitLen`)',
    'gcdrow.lean_alloc_small_object_core': 'mimalloc.cpp:39-52, lean_alloc_small_object_core (the row starting `gcdBitLen`)',
    'gcdrow.lean_alloc_memory': 'object.cpp:354-377, lean_alloc_memory (the row starting `gcdBitLen`)',
    'dropledger.set_next': 'object.cpp:317-353, set_next (the row starting `DropLedgerOK`)',
    'dropledger.lean_del_core_other': 'object.cpp:402-406, in lean_del_core_other (the row starting `DropLedgerOK`)',
    'dropledger.lean_dec_ref_cold': 'object.cpp:478-483, in lean_dec_ref_cold (the row starting `DropLedgerOK`)',
    'dropledger.set_next2': 'object.cpp:317-332, set_next (the row starting `DropLedgerOK`)',
    'dropledger.lean_del_core_other2': 'object.cpp:423-425, in lean_del_core_other (the row starting `DropLedgerOK`)',
    'dropledger.lean_dec_ref': 'lean.h:749-755, lean_dec_ref (the row starting `DropLedgerOK`)',
    'dropledger.dec': 'object.cpp:340-353, dec (the row starting `DropLedgerOK`)',
    'excl.lean_is_exclusive': 'lean.h:790-796, lean_is_exclusive (the row starting `StaleOnly`)',
    'copyarr.lean_copy_expand_array': 'object.cpp:2424-2446, lean_copy_expand_array (the row starting `CopyArrayPreGlobal`)',
    'copyarr.lean_array_is_marked_linear': 'lean.h:1080-1083, lean_array_is_marked_linear (the row starting `CopyArrayPreGlobal`)',
    'copyarr.lean_is_marked_linear_core': 'lean.h:821-823, lean_is_marked_linear_core (the row starting `CopyArrayPreGlobal`)',
    'copyarr.lean_array_size': 'lean.h:1054-1058, lean_array_size (the row starting `CopyArrayPreGlobal`)',
    'copyarr.lean_to_array': 'lean.h:781, lean_to_array (the row starting `CopyArrayPreGlobal`)',
    'copyAlloc.lean_alloc_array': 'lean.h:1047-1052, lean_alloc_array (the row starting `OwnStepS` `alloc`)',
    'park.lean_st_ref_get2': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `GState.callPark`)",
    'park.lean_dec_ref_cold': "object.cpp:469-476, lean_dec_ref_cold's test and fetch_add (the row starting `GState.callPark`)",
    'park.dec': "object.cpp:340-350, dec's test and fetch_add, a deletion's drop of a child (the row starting `GState.callPark`)",
    'rel.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `RelAct` (`check`)",
    'rel.lean_st_ref_get_open': "io.cpp:1539, lean_st_ref_get's opening exchange (the row starting `RelAct` (`check`)",
    'rel.lean_st_ref_get_inc': "io.cpp:1541, lean_st_ref_get's inc(val) (the row starting `RelAct` (`check`)",
    'rel.lean_st_ref_get_close': "io.cpp:1542, lean_st_ref_get's restoring exchange (the row starting `RelAct` (`check`)",
    'episode.lean_st_ref_get': "io.cpp:1539-1542, lean_st_ref_get's two exchanges and inc(val) (the row starting `EpisodeReplay.Context`)",
    'episode.lean_inc': 'lean.h:756, lean_inc (the row starting `EpisodeReplay.Context`)',
    'episode.inc': "object.h:43, the C++ inc delegating to lean_inc (the row starting `EpisodeReplay.Context`)",
    'episode.lean_inc_ref': 'lean.h:742-744, lean_inc_ref (the row starting `EpisodeReplay.Context`)',
    'episode.lean_inc_ref_n2': 'lean.h:722-740, lean_inc_ref_n (the row starting `EpisodeReplay.Context`)',
    'copyAlloc.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `OwnStepS` `alloc`)",
    'getwin.window': "io.cpp:1531-1547, lean_st_ref_get's shared branch: OtherStepT.callWin, OwnGet (the row starting `RunState.callWin`)",
    'getwin.put': "io.cpp:1576-1585, a put into an open window's null slot, excluded by the client protocol: OtherStepT.callWinRec (the row starting `RunState.callWin`)",
    'phaserd.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `PhaseRD`)",
    'phaserd.lean_st_ref_get2': "io.cpp:1539-1542, lean_st_ref_get's two exchanges (the row starting `PhaseRD`)",
    'phaserd.delLoop': "object.cpp:478-484, lean_dec_ref_cold's free loop (the row starting `PhaseRD`)",
    'phaserd.lean_del_core': 'object.cpp:433-444, lean_del_core (the row starting `PhaseRD`)',
    'copyPrim.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `OwnStepS` `prim`)",
    'copyUpdate.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `OwnStepS` `update`)",
    'copyThunk.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `OwnStepS` `thunk`)",
    'copyRefx.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `OwnStepS` `refx`)",
    'copyWalk.lean_st_ref_get': "io.cpp:1531-1547, lean_st_ref_get's shared branch (the row starting `OwnStepS` `walk`)",
}

# A citation's file is the whole run of non-delimiter characters before its
# `:line`, so `Fake-Big/Div.lean:N` names `Fake-Big/Div.lean`, not
# `Big/Div.lean`; and every source file's name (`EXT`) followed by a colon
# and a digit, with spaces, emphasis or backticks either side of the colon,
# must lie in a citation, as must one followed, within three other
# characters, by a digit, an `L` and a digit (a permalink's `#L478`) or
# `line`/`lines` and a digit (`object.cpp (478-483)`,
# `` `object.cpp`, line 478 ``) (`LOOSE`), else the audit fails; a range runs
# to its last digit and is followed, after any closing backtick, by no other
# range syntax (`-`, an en or em dash, `..`, `:` or a comma and a digit,
# past spaces, emphasis or backticks on either side), so
# `Div.c:1-2-3`, `Div.c:1..3` or `` `Div.c:1`, `2` `` is no citation;
# `Div.c: 3` and `` `Div.c`:3 `` are no citation either, and fail as unread.
NAMECH = r'[^\s`\'"()\[\]{}<>,;:*]'
CITE = re.compile(r'(?<!' + NAMECH + r')(' + NAMECH + r'+?\.' + EXT + r'):(\d+)(?:-(\d+))?'
                  r'(?!`?(?:[-\d\u2013\u2014]|\.\.|:\d|[ \t*_`]*,[\s*_`]*\d|[ \t*_`]*(?:[-\u2013\u2014]|\.\.|:)[\s*_`]*\d))')
LOOSE = re.compile(r'\.' + EXT + r'(?![A-Za-z0-9])(?:\?[^\s#`]*)?(?:[ \t*_`]*:[\s*_`]*|`?[^\w\n]{0,3})(?:L|lines?\s*)?\d')


# Memoized: the self-test checks the same blobs at each mutation.
@functools.lru_cache(maxsize=None)
def git_lines(src, commit, path):
    r = subprocess.run(['git', '-C', src, 'show', f'{commit}:{path}'], capture_output=True)
    if r.returncode != 0:
        return None
    return r.stdout.split(b'\n')


@functools.lru_cache(maxsize=None)
def lean_prefix():
    try:
        return subprocess.run(['lean', '--print-prefix'], capture_output=True, check=True,
                              text=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


@functools.lru_cache(maxsize=None)
def toolchain_copy(path):
    prefix = lean_prefix()
    if prefix is None:
        return None
    if path.startswith('src/Init/') or path.startswith('src/Lean/'):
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
        grammars, located = {}, []
        for k, f, _ in GRAMMARS:
            grammars[k], prob = read_source(root, f)
            if prob:
                located.append(prob)
        tc = open(os.path.join(root, 'lean-toolchain')).read().strip()
        trust_text = open(os.path.join(root, TRUST)).read()
    except OSError as e:
        return [f'cannot read: {e}'], 0
    # The rows' problems do not stop the pin checks below, which still run.
    doc = list(located)
    for n in unread_lines(trust_text, [grammars[k] for k, f, _ in GRAMMARS if source_file(f) == TRUST]):
        doc.append(f'{TRUST} line {n} cites the runtime by line but is no row the audit reads '
                    '(a row of `ROWS` or a grammar)')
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
        return doc + probs, 0
    probs = doc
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
        if path in PATHS:
            if PATHS[path] != origin:
                probs.append(f'line {n}: {origin} {path} is not the canonical {PATHS[path]} {path}')
        elif canon is None:
            probs.append(f'line {n}: {path} is no canonical file of the inventory')
        else:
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
        ranges.append((site, path, a, b))
    for site in SITES:
        if site not in seen:
            probs.append(f'the site {site} ({SITES[site]}) has no row')
    if len(grammars) != len(GRAMMARS):
        probs.append('two grammars share a site prefix')
    for site in seen:
        if site.split('.')[0] not in grammars:
            probs.append(f'the site {site} belongs to no grammar')
    exact = set()
    foreign = 0
    for k, src, _ in GRAMMARS:
        f = source_label(src)
        mine = [r for r in ranges if r[0].split('.')[0] == k]
        spans = [m.span() for m in CITE.finditer(grammars[k])]
        for x in LOOSE.finditer(grammars[k]):
            if not any(i <= x.start() < j for i, j in spans):
                probs.append(f'{f} has a citation the audit cannot read at offset {x.start()}')
        for m in CITE.finditer(grammars[k]):
            name, a = m.group(1), int(m.group(2))
            b = int(m.group(3)) if m.group(3) else a
            if name in FOREIGN and k in FOREIGN_ROWS:
                foreign += 1
                if a < 1 or b < a:
                    probs.append(f'{f} cites {m.group(0)}, a reversed range or a line 0')
                continue
            path = resolve(name)
            hit = [r for r in mine if r[1] == path and r[2] <= a and b <= r[3]]
            if path is None:
                probs.append(f'{f} cites {m.group(0)}, a file of no canonical path')
            elif b < a:
                probs.append(f'{f} cites {m.group(0)}, a reversed range')
            elif not hit:
                probs.append(f'{f} cites {m.group(0)}, inside no pinned range')
            for r in mine:
                if r[1] == path and r[2] == a and r[3] == b:
                    exact.add(r[0])
    for r in ranges:
        if r[0] not in exact:
            probs.append(f'the pinned range {r[0]} ({os.path.basename(r[1])}:{r[2]}-{r[3]}) is cited '
                         'nowhere in the grammar')
    counts = {k: sum(1 for _, f in rows if f[0].split('.')[0] == k) for k, _, _ in GRAMMARS}
    counts['_foreign'] = foreign
    return probs, counts


def run(root):
    if os.environ.get('LOM_AUDIT_OPTOUT') == '1':
        print('runtime audit: OPTED OUT (LOM_AUDIT_OPTOUT=1): not evidence for a change '
              'to the runtime pins, the decimal or gcd grammar, the deletion steps or a row of '
              f'{TRUST} citing the runtime')
        return 0
    src = os.environ.get('LOM_LEAN4_SRC')
    if not src:
        print('runtime audit: LOM_LEAN4_SRC is not set (a leanprover/lean4 checkout holding '
              'the pinned commit; see README.md)')
        return 1
    probs, n = check(root, src)
    if probs:
        print('runtime audit: FAILED'); print('\n'.join(probs)); return 1
    for k, _, name in GRAMMARS:
        if k not in ROW_PREFIXES:
            print(f'runtime audit: {n[k]} runtime ranges match the pinned commit and are each cited by '
                  f'{name}: OK')
    print(f'runtime audit: {sum(n[k] for k in ROW_PREFIXES)} runtime ranges match the pinned commit and are '
          f'each cited by its row, of {len(ROWS)} other rows of {TRUST}: OK')
    print(f"runtime audit: {n['_foreign']} citations of mimalloc's sources, outside the Lean repository, "
          "listed and not hashed")
    return 0


def self_test(root):
    global GRAMMARS
    src = os.environ.get('LOM_LEAN4_SRC')
    if not src:
        print('runtime audit self-test: LOM_LEAN4_SRC is not set'); return 1
    base, _ = check(root, src)
    if base:
        print('runtime audit self-test: the tree itself fails:'); print('\n'.join(base)); return 1
    pins0 = open(os.path.join(root, PINS)).read()
    gram0 = open(os.path.join(root, GRAMMAR)).read()
    tc0 = open(os.path.join(root, 'lean-toolchain')).read().strip()
    trust0 = open(os.path.join(root, TRUST)).read()
    prow, _ = trust_row(trust0, PLATFORM_CELL)
    mrow, _ = trust_row(trust0, M_RC_CELL)
    theading = TRUST_HEADING
    other = next(l for l in trust0.split('\n') if l.startswith('| `Layout.*` |'))
    GCD = next(f for p, f, _ in GRAMMARS if p == 'gcd')
    gcd0 = open(os.path.join(root, GCD)).read()
    DEL = next(f for p, f, _ in GRAMMARS if p == 'del')
    del0 = open(os.path.join(root, DEL)).read()
    rows = [l for l in pins0.split('\n') if l.startswith('dec.')]
    grows = [l for l in pins0.split('\n') if l.startswith('gcd.')]
    drows = [l for l in pins0.split('\n') if l.startswith('del.')]
    ba_row = next(l for l in grows if 'ByteArray/Basic.c' in l)
    keys = dict(ROWS)
    brow, _ = row_locate(trust0, keys['box'])
    srow, _ = row_locate(trust0, keys['dels'])
    crow, _ = row_locate(trust0, keys['copyAlloc'])
    arow, _ = row_locate(trust0, keys['alloc'])
    mrkrow, _ = row_locate(trust0, keys['mark'])
    wrow, _ = row_locate(trust0, keys['actor'])
    bpin = next(l for l in pins0.split('\n') if l.startswith('box.lean_is_scalar '))
    iopin = next(l for l in pins0.split('\n') if ' src/runtime/io.cpp ' in l)
    rcpin = next(l for l in pins0.split('\n') if ' src/Lean/Compiler/LCNF/ExplicitRC.lean ' in l)

    def in_row(row, a, b):
        assert a in row, (a, row[:40])
        return {TRUST: trust0.replace(row, row.replace(a, b, 1))}
    r0 = rows[0].split()

    def edit_row(i, j, v):
        f = rows[i].split(); f[j] = v
        return pins0.replace(rows[i], ' '.join(f))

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
        ('a review line naming another commit',
         re.sub(r'(?m)^review .*$', 'review ' + tc0 + ' ' + '1' * 40 + ' x', pins0),
         gram0, 'without a recorded review'),
        ('a review line naming another toolchain',
         re.sub(r'(?m)^review (\S+)', 'review leanprover/lean4:v0', pins0), gram0, 'without a recorded review'),
        ('a review line naming no commit',
         re.sub(r'(?m)^review .*$', 'review ' + tc0, pins0), gram0, 'without a recorded review'),
        ('a short commit', re.sub(r'(?m)^commit (\w+)$', 'commit 4b0b4e96', pins0), gram0, 'not a full SHA'),
        ('another toolchain', re.sub(r'(?m)^toolchain .*$', 'toolchain leanprover/lean4:v0', pins0), gram0,
         'is not lean-toolchain'),
        ('an uncited citation', pins0, gram0 + '\n-- Div.c:1-2\n', 'inside no pinned range'),
        ('a pinned range cited nowhere', pins0,
         gram0.replace('Div.c:3474-3478', 'Div.c:3475-3478'), 'cited nowhere'),
        ('a path suffix of no canonical file', pins0, gram0 + '\n-- Data/Basic.c:1-2\n', 'no canonical path'),
        ('a path suffix of a noncanonical Basic.lean', pins0,
         gram0.replace('Big/Basic.lean:681-690', 'Nat/Basic.lean:681-690'), 'no canonical path'),
        ('a citation inside a longer path', pins0,
         gram0.replace('`Big/Div.lean:350-356`', '`Fake-Big/Div.lean:350-356`'),
         'cites Fake-Big/Div.lean:350-356, a file of no canonical path'),
        ('a citation after a plus', pins0, gram0 + '\n-- Fake+Big/Div.lean:1-2\n',
         'cites Fake+Big/Div.lean:1-2, a file of no canonical path'),
        ('a citation the audit cannot read', pins0, gram0 + '\n-- (.lean:3)\n',
         'has a citation the audit cannot read'),
        ('a range with a tail after two hyphens', pins0,
         gram0.replace('Div.c:3474-3478', 'Div.c:3474-3478--999999'), 'has a citation the audit cannot read'),
        ('a range written with an en dash', pins0, gram0.replace('Div.c:3474-3478', 'Div.c:3474\u20133478'),
         'has a citation the audit cannot read'),
        ('a range written with two dots', pins0, gram0.replace('Div.c:3474-3478', 'Div.c:3474..3478'),
         'has a citation the audit cannot read'),
        ('a line after a space', pins0, gram0 + '\n-- Div.c: 3474\n', 'has a citation the audit cannot read'),
        ('a citation of the right lines in another file', pins0,
         gram0.replace('Div.c:3474-3478', 'Basic.c:3474-3478'), 'cites Basic.c:3474-3478, inside no pinned range'),
        ('a range with a third endpoint', pins0, gram0.replace('Div.c:3474-3478', 'Div.c:3474-3478-999999'),
         'has a citation the audit cannot read'),
        ('a reversed citation', pins0, gram0 + '\n-- Div.c:3478-3474\n', 'a reversed range'),
        ('a site of no grammar', pins0.replace(rows[0], 'zzz.' + rows[0]), gram0, 'belongs to no grammar'),
        ('the platform row removed', pins0, {TRUST: trust0.replace(prow + '\n', '')},
         f'has 0 lines with a cell `{PLATFORM_CELL}`'),
        ('the platform row duplicated', pins0, {TRUST: trust0.replace(prow, prow + '\n' + prow)},
         f'has 2 lines with a cell `{PLATFORM_CELL}`'),
        ('a copy of the platform row with a comment marker in a code span', pins0,
         {TRUST: trust0.replace(prow, prow + '\n' + prow[:-1] + ' `<!--` |')},
         f'has 2 lines with a cell `{PLATFORM_CELL}`'),
        ('the platform row only inside an HTML comment', pins0,
         {TRUST: trust0.replace(prow, '<!--\n' + prow + '\n-->')}, f'has its row `{PLATFORM_CELL}` outside'),
        ('the platform row after a comment closed on its line', pins0,
         {TRUST: trust0.replace(prow, '<!-- x --> ' + prow)}, f'has its row `{PLATFORM_CELL}` outside'),
        ('the platform row detached from the table by a blank line', pins0,
         {TRUST: trust0.replace(prow, '\n' + prow)}, f'has its row `{PLATFORM_CELL}` outside'),
        ('the platform row indented', pins0,
         {TRUST: trust0.replace(prow, '    ' + prow)}, f'has its row `{PLATFORM_CELL}` outside'),
        ('the whole section in a backtick fence', pins0,
         {TRUST: trust0.replace(theading, '```' + '\n\n' + theading).replace(prow, prow + '\n```')},
         'which could hide the section'),
        ('the whole section in a tilde fence', pins0,
         {TRUST: trust0.replace(theading, '~~~' + '\n\n' + theading).replace(prow, prow + '\n~~~')},
         'which could hide the section'),
        ('the whole section in a four-backtick fence, a three-backtick line before it', pins0,
         {TRUST: trust0.replace(theading, '````\n```' + '\n\n' + theading).replace(prow, prow + '\n````')},
         'which could hide the section'),
        ('a fence opened in a list item before the section', pins0,
         {TRUST: trust0.replace(theading, '- ```\n  x' + '\n\n' + theading)},
         'which could hide the section'),
        ('the whole section in an HTML comment', pins0,
         {TRUST: trust0.replace(theading, '<!--' + '\n\n' + theading).replace(prow, prow + '\n-->')},
         'which could hide the section'),
        ('the whole section in a comment opened with text', pins0,
         {TRUST: trust0.replace(theading, '<!--draft' + '\n\n' + theading).replace(prow, prow + '\n-->')},
         'which could hide the section'),
        ('the whole section in a pre block', pins0,
         {TRUST: trust0.replace(theading, '<pre>' + '\n\n' + theading).replace(prow, prow + '\n</pre>')},
         'which could hide the section'),
        ('a div block before the section', pins0,
         {TRUST: trust0.replace(theading, '<div>' + '\n\n' + theading)},
         'which could hide the section'),
        ('a CDATA block around the section', pins0,
         {TRUST: trust0.replace(theading, '<![CDATA[' + '\n\n' + theading).replace(prow, prow + '\n]]>')},
         'which could hide the section'),
        ('the heading right after a div line, no blank line', pins0,
         {TRUST: trust0.replace('\n\n' + theading, '\n<div>\n' + theading, 1)},
         'at column 0 after a blank line'),
        ('the heading indented as code', pins0,
         {TRUST: trust0.replace(theading, '    ' + theading)}, 'at column 0 after a blank line'),
        ('a second heading in setext form', pins0,
         {TRUST: trust0 + '\nTrusted definitions\n---\n'}, 'has 2 `Trusted definitions` headings'),
        ('a citation in a link destination only', pins0,
         {TRUST: trust0.replace(prow, prow.replace('`platform.cpp:12-18`', '[source](platform.cpp:12-18)', 1))},
         'with HTML or a link'),
        ('a citation in an HTML attribute only', pins0,
         {TRUST: trust0.replace(prow, prow.replace('`platform.cpp:12-18`', '<span title="platform.cpp:12-18">s</span>', 1))},
         'with HTML or a link'),
        ('a citation with its line number apart', pins0,
         {TRUST: trust0.replace(prow, prow.replace('`platform.cpp:12-18`', '`platform.cpp` 12-18', 1))},
         'a citation the audit cannot read'),
        ('a second heading reworded', pins0,
         {TRUST: trust0 + '\n## Trusted Definitions (v2)\n'}, 'has 2 `Trusted definitions` headings'),
        ('YAML front matter before the section', pins0,
         {TRUST: '---\ntitle: x\n---\n\n' + trust0}, 'which could hide the section'),
        ('a second heading with closing hashes', pins0,
         {TRUST: trust0 + '\n' + theading + ' ##\n'}, 'has 2 `Trusted definitions` headings'),
        ('a hidden copy of the section before the visible one', pins0,
         {TRUST: trust0.replace(theading, '<!--\n' + theading + '\n-->\n\n' + theading, 1)},
         'has 2 `Trusted definitions` headings'),
        ('a two-column separator', pins0,
         {TRUST: trust0.replace(TRUST_HEADER + '\n|---|---|---|---|', TRUST_HEADER + '\n|---|---|', 1)},
         'no four-column trusted-definitions table'),
        ('a platform citation moved off its pin', pins0,
         {TRUST: trust0.replace('`platform.cpp:12-18`', '`platform.cpp:12-19`')},
         'cites platform.cpp:12-19, inside no pinned range'),
        ('a platform citation moved to the decimal grammar', pins0,
         {TRUST: trust0.replace('`platform.cpp:12-18`', '`platform.cpp`'),
          GRAMMAR: gram0 + '\n-- platform.cpp:12-18\n'},
         'DecGrammar.lean cites platform.cpp:12-18, inside no pinned range'),
        ('a platform citation moved to another row', pins0,
         {TRUST: trust0.replace('`Prelude.lean:2925-2926`', '`Prelude.lean`')
                       .replace(other, other[:-1] + ' `Prelude.lean:2925-2926` |')},
         'plat.usizeSize (Prelude.lean:2925-2926) is cited nowhere'),
        ('a changed gcd digest',
         pins0.replace(grows[0], ' '.join(grows[0].split()[:5] + ['0' * 64])), gram0, 'changed'),
        ('a dropped gcd row', pins0.replace(grows[0] + '\n', ''), gram0, 'has no row'),
        ('a gcd citation outside any pin', pins0, {GCD: gcd0 + '\n-- Div.c:1-2\n'},
         'GcdGrammar.lean cites Div.c:1-2, inside no pinned range'),
        ('a gcd citation of a decimal-only pin', pins0, {GCD: gcd0 + '\n-- Div.c:3474-3478\n'},
         'GcdGrammar.lean cites Div.c:3474-3478, inside no pinned range'),
        ('a ByteArray/Basic.c citation as a bare Basic.c, resolving to Big/Basic.c', pins0,
         {GCD: gcd0.replace('ByteArray/Basic.c:628-639', 'Basic.c:628-639')},
         'GcdGrammar.lean cites Basic.c:628-639, inside no pinned range'),
        ('a ByteArray/Basic.c pin moved to Big/Basic.c',
         pins0.replace(ba_row, ba_row.replace('Init/Data/ByteArray/Basic.c', 'Init/Data/Nat/Big/Basic.c')),
         gram0, 'GcdGrammar.lean cites ByteArray/Basic.c:628-639, inside no pinned range'),
        ('a gcd citation the audit cannot read', pins0, {GCD: gcd0 + '\n-- (Mul.c: 3)\n'},
         'has a citation the audit cannot read'),
        ('a gcd site of no grammar', pins0.replace(grows[0], 'zzz.' + grows[0]), gram0, 'belongs to no grammar'),
        ('a drifted del pin',
         pins0.replace(drows[0], ' '.join(drows[0].split()[:5] + ['0' * 64])), gram0, 'changed'),
        ('a dropped del row', pins0.replace(drows[0] + '\n', ''), gram0, 'has no row'),
        ('a del site no deletion step cites', pins0,
         {DEL: del0.replace('lean.h:694-697', 'lean.h')},
         'del.neverFreed (lean.h:694-697) is cited nowhere'),
        ('a del citation outside any pin', pins0, {DEL: del0 + '\n-- object.cpp:1-2\n'},
         'OwnDel.lean cites object.cpp:1-2, inside no pinned range'),
        ('a del citation of a gcd-only pin', pins0, {DEL: del0 + '\n-- object.cpp:2249-2281\n'},
         'OwnDel.lean cites object.cpp:2249-2281, inside no pinned range'),
        ('an rc pin cited at no exact endpoints', pins0,
         {TRUST: trust0.replace(mrow, mrow.replace('lean.h:393-403', 'lean.h:393-402'))},
         'rc.getRc (lean.h:393-403) is cited nowhere'),
        ('an rc citation of a range only other groups pin', pins0,
         {TRUST: trust0.replace(mrow, mrow.replace('rests on this premise.', 'rests on this premise (object.cpp:329-332).', 1))},
         'cites object.cpp:329-332, inside no pinned range'),
        ('a changed digest of a row pin', pins0.replace(bpin, bpin[:-64] + '0' * 64), gram0,
         'box.lean_is_scalar: the digest of src/include/lean/lean.h:375-377 changed'),
        ('a row pin dropped', pins0.replace(bpin + '\n', ''), gram0, 'the site box.lean_is_scalar ('),
        ('a row citation moved off its pin', pins0, in_row(brow, 'lean.h:375-377', 'lean.h:375-378'),
         'cites lean.h:375-378, inside no pinned range'),
        ("a row citing another row's pin", pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, object.cpp:469-484 |'),
         '(the row `` `box` ``) cites object.cpp:469-484, inside no pinned range'),
        ('a row pin cited at no exact endpoints', pins0, in_row(srow, 'object.cpp:469-484', 'object.cpp:470-484'),
         'dels.lean_dec_ref_cold2 (object.cpp:469-484) is cited nowhere'),
        ('the copied row citation moved off its pin', pins0, in_row(crow, 'lean.h:1047-1052', 'lean.h:1047-1053'),
         'cites lean.h:1047-1053, inside no pinned range'),
        ('a table row of no key citing the runtime', pins0,
         {TRUST: trust0.replace(brow, brow + '\n| `zzz` | x | y | lean.h:375-377 |')}, 'no row the audit reads'),
        ('prose citing the runtime', pins0, {TRUST: trust0 + '\nSee object.cpp:478.\n'}, 'no row the audit reads'),
        ('prose citing bare lines', pins0, {TRUST: trust0 + '\nSee lines 454-471.\n'}, 'no row the audit reads'),
        ('prose with a file and a line apart', pins0, {TRUST: trust0 + '\nSee object.cpp 478.\n'},
         'no row the audit reads'),
        ('bare lines in a row', pins0, in_row(brow, 'lean.h:375-377', 'lines 375-377'), 'line number and no file'),
        ('a code name and a bare line number in a row', pins0, in_row(brow, 'lean.h:375-377', '`lean_is_scalar` 375'),
         'line number and no file'),
        ('a file and its line apart in a row', pins0, in_row(brow, 'lean.h:375-377', 'lean.h 375-377'),
         'a file and a line number apart'),
        ("a row's key removed", pins0, {TRUST: trust0.replace(brow + '\n', '')},
         'has 0 rows whose first cell starts `` `box` ``'),
        ("a row's key duplicated", pins0, {TRUST: trust0.replace(brow, brow + '\n' + brow)},
         'has 2 rows whose first cell starts `` `box` ``'),
        ('the copied row removed', pins0, {TRUST: trust0.replace(crow + '\n', '')},
         'has 0 lines with the copied-relations cells'),
        ('the copied row duplicated', pins0, {TRUST: trust0.replace(crow, crow + '\n' + crow)},
         'has 2 lines with the copied-relations cells'),
        ('the copied row detached from its table', pins0, {TRUST: trust0.replace(crow, '\n' + crow)},
         'outside the copied-relations table'),
        ('a second copied-relations heading', pins0, {TRUST: trust0 + '\n### Copied relations\n'},
         'has 2 `Copied relations` headings'),
        ('a citation of a mimalloc file not listed', pins0,
         in_row(arow, 'src/alloc/free.c:417-426', 'src/alloc/os.c:417-426'),
         'cites src/alloc/os.c:417-426, a file of no canonical path'),
        ('a reversed mimalloc citation', pins0, in_row(arow, 'src/alloc/free.c:417-426', 'src/alloc/free.c:426-417'),
         'cites src/alloc/free.c:426-417, a reversed range'),
        ('a row pin at the stage0 copy of io.cpp',
         pins0.replace(iopin, iopin.replace(' src/runtime/io.cpp ', ' stage0/src/runtime/io.cpp ')), gram0,
         'is not the canonical'),
        ('an ExplicitRC.lean pin under the other origin',
         pins0.replace(rcpin, rcpin.replace('toolchain-lean', 'upstream-git', 1)), gram0, 'is not the canonical'),
        ('HTML in a row outside a code span', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377 <b>x</b> |'),
         'with HTML or a link'),
        ('a link in the copied row', pins0, in_row(crow, 'lean.h:1047-1052', '[lean.h:1047-1052](x)'),
         'with HTML or a link'),
        ('a comment hiding the copied-relations table', pins0,
         {TRUST: trust0.replace(COPY_HEADING + '\n', COPY_HEADING + '\n\n<!--\n', 1)},
         'between its `Copied relations` heading and its table'),
        ('a heading between the copied-relations heading and its table', pins0,
         {TRUST: trust0.replace(COPY_HEADING + '\n', COPY_HEADING + '\n\n#### Other\n', 1)},
         'between its `Copied relations` heading and its table'),
        ('a comment after a backtick paired across cells', pins0,
         in_row(brow, '| lean.h:375-377 |', '` | <!-- x --> lean.h:375-377 ` |'), 'with HTML or a link'),
        ('a row citation in parentheses', pins0, in_row(brow, 'lean.h:375-377', 'lean.h (375\u2013377)'),
         'has a citation the audit cannot read'),
        ('a permalink line in prose', pins0, {TRUST: trust0 + '\nSee object.cpp#L478-L483.\n'},
         'no row the audit reads'),
        ('a file and a line word in a row', pins0, in_row(brow, 'lean.h:375-377', '`lean.h`, line  375'),
         'has a citation the audit cannot read at offset'),
        ('a mimalloc citation in a grammar of no exemption', pins0, gram0 + '\n-- src/alloc/free.c:417-426\n',
         'cites src/alloc/free.c:417-426, a file of no canonical path'),
        ("this repository's file cited by line in the row that once cited one", pins0,
         in_row(wrow, '`incRefN`, LeanObjectModel/RC.lean', 'LeanObjectModel/RC.lean:80'),
         'cites LeanObjectModel/RC.lean:80, a file of no canonical path'),
        ('a spaced range tail', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, lean.h:375 \u2013 999999 |'),
         'has a citation the audit cannot read at offset'),
        ('a citation across a soft wrap in prose', pins0, {TRUST: trust0 + '\nSee object.cpp:\n478-483.\n'},
         'no row the audit reads'),
        ('a citation across two soft wraps in prose', pins0,
         {TRUST: trust0 + '\nSee `object.cpp\n:\n478-483`.\n'}, 'no row the audit reads'),
        ('a spaced dot range tail', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377 .. 999999 |'),
         'has a citation the audit cannot read at offset'),
        ('a spaced colon range tail', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377 : 999999 |'),
         'has a citation the audit cannot read at offset'),
        ('spaces after a citation colon', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, object.cpp:   478 |'),
         'has a citation the audit cannot read at offset'),
        ('spaces after a citation colon in a grammar', pins0, gram0 + '\n-- Div.c:   3474\n',
         'has a citation the audit cannot read'),
        ('a citation of the build configuration', pins0,
         in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, src/CMakeLists.txt:880 |'),
         'cites src/CMakeLists.txt:880, a file of no canonical path'),
        ('a code name and a parenthesized range in a row', pins0,
         in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, `lean_dec_ref` (749\u2013755) |'), 'line number and no file'),
        ('a comment after two literal backslashes and a code span', pins0,
         in_row(brow, '| lean.h:375-377 |', '| \\\\`x` <!-- lean.h:375-377 --> `y` lean.h:375-377 |'),
         'with HTML or a link'),
        ('spaces around a citation colon', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, object.cpp :  478 |'),
         'has a citation the audit cannot read at offset'),
        ('a grammar citation split after its colon', pins0, gram0 + '\n-- Div.c:\n3474\n',
         'has a citation the audit cannot read'),
        ('a range after a formatted citation and a comma', pins0,
         in_row(brow, '| lean.h:375-377 |', '| `lean.h:375-377`, 999999-1000000 |'),
         'has a citation the audit cannot read at offset'),
        ('a range after a citation, a space and a comma', pins0,
         in_row(brow, '| lean.h:375-377 |', '| lean.h:375-377 , 999999 |'), 'has a citation the audit cannot read at offset'),
        ('a qualified name and a parenthesized range', pins0,
         in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, `object_compactor::insert_ref` (340\u2013348) |'),
         'line number and no file'),
        ('a range in a second code span after a citation', pins0,
         in_row(brow, '| lean.h:375-377 |', '| `lean.h:375-377`, `999999-1000000` |'),
         'has a citation the audit cannot read at offset'),
        ('a line range in emphasis after a file', pins0,
         in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, `object.cpp`: **478\u2013483** |'),
         'has a citation the audit cannot read at offset'),
        ('a file in emphasis before its colon', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, **object.cpp**: 478 |'),
         'has a citation the audit cannot read at offset'),
        ('a file in underscores before its colon', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, _object.cpp_:478 |'),
         'has a citation the audit cannot read at offset'),
        ('a range in emphasis after a citation and a comma', pins0,
         in_row(brow, '| lean.h:375-377 |', '| lean.h:375-377, **999-1000** |'), 'has a citation the audit cannot read at offset'),
        ('an emphasized range tail after a dash', pins0,
         in_row(brow, '| lean.h:375-377 |', '| lean.h:375-377 \u2013 **999** |'), 'has a citation the audit cannot read at offset'),
        ('a range tail after a closing backtick and a dash', pins0,
         in_row(brow, '| lean.h:375-377 |', '| `lean.h:375-377` \u2013 `999` |'), 'has a citation the audit cannot read at offset'),
        ('a range tail after emphasis', pins0,
         in_row(brow, '| lean.h:375-377 |', '| **lean.h:375-377**\u2013999 |'), 'has a citation the audit cannot read at offset'),
        ('a range tail after emphasis and a comma', pins0,
         in_row(brow, '| lean.h:375-377 |', '| **lean.h:375-377**, 999 |'), 'has a citation the audit cannot read at offset'),
        ('a destructor and a parenthesized range', pins0,
         in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, `~object_compactor()` (340\u2013348) |'), 'line number and no file'),
        ('a signature and a parenthesized range', pins0,
         in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, `object_compactor::insert_ref()` (340\u2013348) |'),
         'line number and no file'),
        ('a citation of a make fragment', pins0, in_row(brow, 'lean.h:375-377 |', 'lean.h:375-377, src/cadical.mk:20-22 |'),
         'cites src/cadical.mk:20-22, a file of no canonical path'),
        ('a comment between escaped backticks', pins0,
         in_row(brow, '| lean.h:375-377 |', '| \\` <!-- lean.h:375-377 --> \\` lean.h:375-377 |'), 'with HTML or a link'),
        ('a permalink with a query string in prose', pins0,
         {TRUST: trust0 + '\nSee [x](https://h/ExplicitRC.lean?plain=1#L454-L471).\n'}, 'no row the audit reads'),
        ('a comment between an unmatched double backtick and a single one', pins0,
         in_row(brow, '| lean.h:375-377 |', '| lean.h:375-377 `` <!-- x --> ` |'), 'with HTML or a link'),
        ('the build template citation moved off its pin', pins0,
         in_row(mrkrow, 'src/stdlib.make.in:141-183', 'src/stdlib.make.in:141-184'),
         'cites src/stdlib.make.in:141-184, inside no pinned range'),
        ('a mimalloc line 0', pins0, in_row(arow, 'src/alloc/free.c:417-426', 'src/alloc/free.c:0'), 'a line 0'),
    ]
    failed = 0
    for desc, pins, gram, want in mutations:
        d = tempfile.mkdtemp(prefix='runtime-audit-', dir=os.environ.get('TMPDIR', '/var/tmp'))
        try:
            os.makedirs(os.path.join(d, 'scripts'))
            files = {source_file(f) for _, f, _ in GRAMMARS}
            texts = gram if isinstance(gram, dict) else {GRAMMAR: gram}
            for f in files:
                os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
            shutil.copy(os.path.join(root, 'lean-toolchain'), d)
            open(os.path.join(d, PINS), 'w').write(pins)
            for f in files:
                open(os.path.join(d, f), 'w').write(texts[f] if f in texts else
                                                    open(os.path.join(root, f)).read())
            probs, _ = check(d, src)
        finally:
            shutil.rmtree(d)
        if any(want in p for p in probs):
            print(f'self-test: rejected: {desc}')
        else:
            print(f'self-test: NOT REJECTED for its reason: {desc}: {probs[:2]}'); failed += 1
    # prose before the section that opens no block: the row still found
    for desc, before in (('a paragraph whose first line is the title', 'Trusted definitions\nare listed below.'),
                         ('a list and a quote', '- an item\n\n> a quote'),
                         ('inline code and a comparison', 'a `code span` and 1 < 2'),
                         ('a line starting with a comparison', '1 < 2 and 64 < n'),
                         ('three backticks inside a line', 'a ``` b')):
        row, prob = trust_row(trust0.replace(theading, before + '\n\n' + theading, 1), PLATFORM_CELL)
        if row == prow:
            print(f'self-test: accepted: {desc} before the section')
        else:
            print(f'self-test: NOT ACCEPTED: {desc} before the section: {prob}'); failed += 1
    # HTML inside a code span in a row: shown literally, so accepted
    row, prob = row_locate(trust0.replace(brow, brow.replace('lean.h:375-377 |', 'lean.h:375-377 `<b>` |', 1)),
                           keys['box'])
    if row is not None and prob is None:
        print('self-test: accepted: HTML inside a code span in a row')
    else:
        print(f'self-test: NOT ACCEPTED: HTML inside a code span in a row: {prob}'); failed += 1
    # a toolchain copy that differs from the commit
    probs, _ = check(root, src, toolchain_lines=lambda p: [b'differs'] * 100000)
    if any('toolchain copy' in p for p in probs):
        print('self-test: rejected: a toolchain copy differing from the commit')
    else:
        print('self-test: NOT REJECTED: a toolchain copy differing from the commit'); failed += 1
    # two grammars at one prefix: the second file would hide the first
    saved = GRAMMARS
    GRAMMARS = saved + ((saved[0][0], 'README.md', 'a second grammar'),)
    try:
        probs, _ = check(root, src)
    finally:
        GRAMMARS = saved
    if any('share a site prefix' in p for p in probs):
        print('self-test: rejected: two grammars at one site prefix')
    else:
        print('self-test: NOT REJECTED: two grammars at one site prefix'); failed += 1
    probs, _ = check(root, '/nonexistent-lean4')
    if any('has no commit' in p for p in probs):
        print('self-test: rejected: a checkout without the commit')
    else:
        print('self-test: NOT REJECTED: a checkout without the commit'); failed += 1
    if failed:
        return 1
    print(f'self-test: the runtime audit rejects each of {len(mutations) + 3} mutations, each for its reason')
    return 0


def main(argv):
    args = argv[1:]
    if args and args[0] == '--self-test':
        return self_test(args[1] if len(args) > 1 else '.')
    return run(args[0] if args else '.')


if __name__ == '__main__':
    sys.exit(main(sys.argv))
