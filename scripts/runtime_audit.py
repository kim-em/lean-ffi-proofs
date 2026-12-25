#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The runtime source audit of the trusted sources (`GRAMMARS`): the decimal split path's grammar,
gcd's, the deletion loop's labelled steps, and the target-platform and `m_rc` premise rows of
docs/TRUST.md.

Usage: python3 -I scripts/runtime_audit.py [ROOT]
       python3 -I scripts/runtime_audit.py --self-test [ROOT]

LeanObjectModel/DecGrammar.lean, LeanObjectModel/GcdGrammar.lean and
LeanObjectModel/OwnDel.lean are trusted readings of the runtime's decimal
printing, `lean_nat_gcd` and `lean_dec_ref_cold`'s deletion loop
(docs/TRUST.md); the target-platform row of docs/TRUST.md is the premise
that the target is little-endian LP64, and its `m_rc` premise row the
premise on the inline count accesses, with where a skipping drop is
linearized (each row read alone: `trust_row`).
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
  opted-out run is not evidence for a change touching the pins or the
  grammar);
- the `toolchain` line must equal lean-toolchain, and the `review` line
  must name that toolchain and the pinned commit: a commit or toolchain
  moved without a recorded review fails (the line binds no row);
- every site in `SITES` (this script's inventory, kept by hand from the
  grammar's definitions) has exactly one row, and every row is a site;
- every row's range is within its file and its digest matches;
- an origin `toolchain-lean` row's lines equal the installed toolchain's
  copy (`lean --print-prefix`): its Lean sources and `lean.h`;
- the grammars' prefixes are distinct, and each site belongs to one
  grammar (its prefix, `dec.`, `plat.`, `gcd.`, `del.` or `rc.`); every `.lean:`, `.c:`, `.cpp:` or `.h:`
  and a digit (or a space and a digit) in a grammar is in a citation the
  audit reads, its file the whole name before the `:`, its range ending
  with no other range syntax after it; every citation is a forward range and
  lies inside a pinned range of that grammar's sites in the file it
  names; and every pinned range is cited with exactly its endpoints at
  least once by its grammar.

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

# Each grammar: its site prefix, its source, and its name in the summary. A
# source is a file, or a pair (file, cell): the one row of docs/TRUST.md's
# `## Trusted definitions` table whose Definition cell is `cell` (`trust_row`).
TRUST = 'docs/TRUST.md'
PLATFORM_CELL = 'the target platform (LP64)'
M_RC_CELL = 'the `m_rc` premise (decision 32 b; PLAN.md, *Concurrency, and the `m_rc` premise*)'
GRAMMARS = (
    ('dec', 'LeanObjectModel/DecGrammar.lean', 'the decimal grammar'),
    ('plat', (TRUST, PLATFORM_CELL), 'the target-platform row'),
    ('gcd', 'LeanObjectModel/GcdGrammar.lean', 'the gcd grammar'),
    ('del', 'LeanObjectModel/OwnDel.lean', 'the deletion steps'),
    ('rc', (TRUST, M_RC_CELL), 'the `m_rc` premise row'),
)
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
    'src/include/lean/lean.h': 'toolchain-lean',
    'src/runtime/object.cpp': 'upstream-git',
    'src/runtime/mimalloc.cpp': 'upstream-git',
    'src/runtime/platform.cpp': 'upstream-git',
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
}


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
    return src if isinstance(src, str) else f'{src[0]} (the row `{src[1]}`)'




TRUST_HEADING = '## Trusted definitions'
TRUST_HEADER = '| Definition | File | What it claims | Evidence |'
TRUST_SEP = re.compile(r'\|(?: *:?-{3,}:? *\|){4}')
# A line before the heading that could open a block hiding what follows:
# a code fence or HTML (three backticks or tildes, or a `<` and a letter,
# `!`, `/` or `?`, first after any indentation, block quote or list
# markers), or a `---` (on line 1, YAML front matter; elsewhere a rule or
# a setext underline, refused alike).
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
    mine = [n for n, l in enumerate(lines)
            if re.search(r'(?:^|(?<!\\)\|)[ \t]*' + re.escape(cell) + r'[ \t]*(?<!\\)\|', l)]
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
    if re.search(r'<[A-Za-z!/?]|-->|\]\(|\]\[', row):
        return None, (f'has its row `{cell}` with HTML or a link, whose text a reader may not see '
                      '(a citation must be visible)')
    if re.search(r'\.(?:lean|c|cpp|h)`?\s+\d', row):
        return None, f'has its row `{cell}` with a file and a line number apart, a citation the audit cannot read'
    t = row.strip()
    cells = [c.strip() for c in re.split(r'(?<!\\)\|', t[1:-1])] if t.endswith('|') else []
    if len(cells) != 4 or cells[0] != cell:
        return None, f'has its row `{cell}` other than four cells, the first `{cell}`'
    return row, None


def read_source(root, src):
    """A grammar's text, and the problem reading it (or None)."""
    text = open(os.path.join(root, source_file(src))).read()
    if isinstance(src, str):
        return text, None
    row, prob = trust_row(text, src[1])
    return (row or ''), (f'{src[0]} {prob}' if prob else None)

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
}

# A citation's file is the whole run of non-delimiter characters before its
# `:line`, so `Fake-Big/Div.lean:N` names `Fake-Big/Div.lean`, not
# `Big/Div.lean`; and every `.lean:`, `.c:`, `.cpp:` or `.h:` followed by a
# digit must lie in a citation (`LOOSE`), else the audit fails; a range runs
# to its last digit and is followed by no other range syntax (`-`, an en or em
# dash, `..`, `:N`, `, N`), so `Div.c:1-2-3` or `Div.c:1..3` is no citation;
# `Div.c: 3` and `` `Div.c`:3 `` are no citation either, and fail as unread.
NAMECH = r'[^\s`\'"()\[\]{}<>,;:*]'
CITE = re.compile(r'(?<!' + NAMECH + r')(' + NAMECH + r'+?\.(?:lean|c|cpp|h)):(\d+)(?:-(\d+))?(?![-\d\u2013\u2014]|\.\.|:\d|,\s*\d)')
LOOSE = re.compile(r'\.(?:lean|c|cpp|h)`?:\s*\d')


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
    except OSError as e:
        return [f'cannot read: {e}'], 0
    probs += located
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
    return probs, {k: sum(1 for _, f in rows if f[0].split('.')[0] == k) for k, _, _ in GRAMMARS}


def run(root):
    if os.environ.get('LOM_AUDIT_OPTOUT') == '1':
        print('runtime audit: OPTED OUT (LOM_AUDIT_OPTOUT=1): not evidence for a change '
              'to the runtime pins, the decimal or gcd grammar, the deletion steps or the target-platform or '
              '`m_rc` premise row')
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
        print(f'runtime audit: {n[k]} runtime ranges match the pinned commit and are each cited by '
              f'{name}: OK')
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
