# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The m_rc accesses of compiled lean.h RC functions (scripts/rc-codegen-check.sh).

    python3 -I scripts/rc_codegen.py ARCH FAMILY ORIG.s PATCHED.s [--expect FILE LABEL]
    python3 -I scripts/rc_codegen.py ARCH FAMILY ORIG.s PATCHED.s --record FILE LABEL

ARCH is x86 or a64, FAMILY clang or gcc. ORIG.s is the assembly of
fixtures/rc_codegen.c built against the header under test (the
toolchain's lean.h, or a mutated copy in the self-test), PATCHED.s the
same file built against lean.h with docs/upstream/relaxed-rc.md's patch,
in which every m_rc access is a relaxed atomic.

An m_rc access is a memory operand whose byte range meets bytes 0-3 of
the address in its base register, which is not the stack pointer (nor
the frame pointer, in a function that sets one up), at a constant
displacement; on x86-64 also any lock-prefixed
instruction, and on AArch64 any call to an outline atomic
(__aarch64_*). In fixtures/rc_codegen.c's functions the only memory
reached through such a register is Lean objects. Checked, in both files:

1. the weak property: every m_rc access is one access of the whole
   32-bit word at displacement 0 (aligned, since objects are 8-aligned),
   by an instruction this script knows. An instruction it does not know
   that touches those bytes fails, and so does any indexed operand (base
   plus register), which it cannot place (INDEXED_OK lists the one
   exception; in the loops, see LOOPS), and any directive that may emit
   code (META). The header initialisers (FRESH)
   may also write the whole 64-bit header word at once. Functions other
   than the fixture's, and code outside every function, must not access
   m_rc;
2. the access comparison: per function, the sequence of m_rc accesses
   (role and mnemonic, in assembly order) is the patched header's, up to
   the known differences below, the kinds docs/upstream/relaxed-rc.md's
   *Codegen comparison* describes;
3. with --expect (the pinned toolchain clang): the whole text of every
   function (instructions and local labels, whitespace collapsed and
   local labels renumbered) is the patched header's, except for the
   differences FILE records under LABEL, which must occur exactly; a
   function that differs is recorded whole (both versions, as a diff
   with full context), so that its unchanged code is fixed too. This
   is what compares operands, branches and control flow. --record
   writes those differences instead (after a reviewed toolchain bump).

Exit 0 on success, 1 with a message per failure otherwise.
"""
import difflib
import re
import sys

# Loops, compared by the weak property and (with --expect) the recorded
# text only: the original header lets the compiler hoist the plain load of
# m_rc out of the loop, the patched one does not (relaxed-rc.md, *Codegen
# comparison*, the last item), and where a load sits relative to a loop
# is not visible in a list of accesses. Both files must only load m_rc.
# Their indexed operands, the array's element stores, are not placed: for
# the pinned clang the recorded text fixes them exactly, for a host
# compiler they are not checked.
LOOPS = {"f_fill64", "f_fill8"}

# Header initialisation of a fresh object, which no other thread can
# reach yet (docs/TRUST.md, the m_rc row, leaves these out of the
# premise): the original header's store of m_rc may merge with the other
# header fields' into one aligned 64-bit access (and GCC reads the old
# word to keep m_cs_sz, which mimalloc initialised). The weak property
# allows accesses at displacement 0 of 4 or 8 bytes. Not compared by
# accesses.
FRESH = {"f_set_st_header", "f_set_non_heap_header"}

# (family, function) -> indexed operands allowed at a displacement below
# 8: GCC keeps lean_dec_ref_known's loop over the two children rolled
# against the patched header and loads child i as `0(%rbp,%rbx,8)`, with
# %rbx = 1, 2 (the object's fields at 8 and 16).
INDEXED_OK = {("gcc", "f_dec_known"): re.compile(r"^movq 0\(%\w+,%\w+,8\), %\w+$")}

LOAD = {"x86": ("load", "movl"), "a64": ("load", "ldr")}


def fold_cmp(seq):
    """x86-64: a load folded into a compare's memory operand
    (`cmpl $1, (%rdi)`) where the patched header's atomic load is a
    separate `movl` (relaxed-rc.md: 'none of clang 23, clang 15 or GCC 11
    folds an atomic load into a cmp memory operand'). Both are one load of
    the word."""
    return [("load", "movl") if t == ("load", "cmpl") else t for t in seq]


def split_rmw(seq):
    """GCC, x86-64: an unlocked read-modify-write of m_rc (`addl %esi,
    (%rdi)`: a load and a store of the aligned word, which another core's
    access may fall between) where the patched header's relaxed load and
    store stay a `movl` pair. Clang emits the RMW for both."""
    out = []
    for t in seq:
        out += [("load", "movl"), ("store", "movl")] if t[0] == "rmw" else [t]
    return out


def reload(orig, patched, arch):
    """lean_dec_ref_known: the original's reads of the count (in
    lean_is_exclusive, then lean_dec_ref) merge, the patched header's
    relaxed loads do not, so the patched code has exactly one more load
    (relaxed-rc.md: 'a reload in lean_dec_ref_known')."""
    return any(patched[i] == LOAD[arch] and patched[:i] + patched[i + 1:] == orig
               for i in range(len(patched)))


def weak_only(orig, patched, arch):
    """GCC lays lean_dec_ref_known out differently with the patch
    (relaxed-rc.md: it 'reorders the child-decrement branches'; here it
    also keeps the loop over the two children rolled), so the static
    lists of accesses are not comparable: the weak property only, and
    the summary says so."""
    return True


# The normalisations each (arch, family) applies to the original's
# accesses before the comparison, and the relations allowed per function
# after it.
NORMS = {
    ("x86", "clang"): [fold_cmp],
    ("x86", "gcc"): [fold_cmp, split_rmw],
    ("a64", "clang"): [],
}
RELATIONS = {
    ("x86", "clang"): {"f_dec_known": reload},
    ("x86", "gcc"): {"f_dec_known": weak_only},
    ("a64", "clang"): {"f_dec_known": reload},
}

# --- assembly parsing ---------------------------------------------------

# Every label that does not start with "." begins a function's code;
# GCC's split-off parts (`f.cold`, `f.part.0`, `f.constprop.0`) are
# appended to `f`.
FUNC = re.compile(r"^([A-Za-z_][\w$]*)((?:\.\w+)*):")
OUTSIDE = "(outside every function)"


# Directives that emit nothing, or only metadata, or alignment padding
# with the default fill (no operand), or on x86-64 the no-op fill 0x90
# (clang's `.prefalign ..., nop` likewise). Any other directive in an
# executable section (`.byte`, `.inst`, `.long`, a `.p2align` with
# another fill ...: it may emit code) fails the check; in a data section
# it is data and is skipped.
_META = (r"^\.(cfi_\w+|loc|file|type|size|globl|global|hidden|protected|weak|local|ident|"
         r"addrsig\w*|att_syntax|previous|pushsection|popsection|subsections_via_symbols)\b"
         r"|^\.prefalign\s+\d+,\s*\.Lfunc_end\d+,\s*nop$")
META = {"x86": re.compile(_META + r"|^\.(p2align|balign|align)\s+\d+(\s*,\s*(0x90)?)?(\s*,\s*\d+)?$"),
        "a64": re.compile(_META + r"|^\.(p2align|balign|align)\s+\d+(\s*,\s*)?(\s*,\s*\d+)?$")}
SECTION = re.compile(r'^\.(text|data|bss)\b|^\.section\s+("[^"]*"|[^,\s]+)\s*(.*)$')
# Sections that hold no code, by name, when their flags do not say x.
DATA_SECTIONS = (".rodata", ".data", ".bss", ".tdata", ".tbss", ".note", ".comment", ".debug",
                 ".eh_frame", ".init_array", ".fini_array", ".llvm_addrsig", ".gcc_except_table")


def executable(sec):
    """Whether a section directive switches to an executable section: a
    .text one, one whose flags contain x, or (failing closed) one whose
    name and flags do not show it holds data only."""
    if sec.group(1):
        return sec.group(1) == "text"
    name, rest = sec.group(2).strip('"'), sec.group(3)
    flags = re.match(r'^,\s*"([^"]*)"', rest)
    if flags and "x" in flags.group(1):
        return True
    return not name.startswith(DATA_SECTIONS)


def functions(path, comment, arch):
    """name -> lines (instructions, local labels ending in ':', and any
    directive in a text section that META does not list, which then
    fails), from compiler -S output (clang or GCC)."""
    out, cur, text_sec = {}, None, True
    for line in open(path):
        s = line.split(comment, 1)[0].strip()
        sec = SECTION.match(s)
        if sec:
            text_sec = executable(sec)
            continue
        m = FUNC.match(s)
        if m:
            cur = out.setdefault(m.group(1), [])
            continue
        if s.startswith(".cfi_endproc") or s.startswith(".Lfunc_end"):
            cur = None
            continue
        if re.match(r"^\.L[\w.$]*:$", s):
            if cur is not None:
                cur.append(s)
            continue
        if not s or META[arch].match(s) or (s.startswith(".") and not text_sec):
            continue
        (out.setdefault(OUTSIDE, []) if cur is None else cur).append(s)
    return out


def is_label(s):
    return s.endswith(":")


def text(body):
    """A function's lines, whitespace collapsed and local labels renumbered
    in order of appearance."""
    labels = {}
    return [re.sub(r"\.L[\w$]+", lambda m: labels.setdefault(m.group(0), f".L{len(labels)}"),
                   re.sub(r"\s+", " ", s)) for s in body]


def text_diff(orig, patched):
    """The unified diff between two functions' texts, with the whole of
    both as context (so that a recorded difference fixes the code around
    it too), hunk headers included; empty if they are equal."""
    return [l for l in difflib.unified_diff(text(orig), text(patched), lineterm="", n=1 << 20)
            if not l.startswith(("--- ", "+++ "))]


def split_ops(s):
    """The operands of an instruction, split at top-level commas."""
    ops, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        ops.append(cur.strip())
    return ops


def num(s):
    return int(s, 0) if s else 0


# x86-64 (AT&T syntax) --------------------------------------------------

X86_MEM = re.compile(r"^(-?(?:0x[0-9a-fA-F]+|\d+))?\((%\w+)?(?:,(%\w+)?(?:,\d)?)?\)$")
X86_RIP = re.compile(r"^[\w.$@+-]+\(%rip\)$")
X86_WIDTH = {"b": 1, "w": 2, "l": 4, "q": 8}
X86_READ = {"cmp", "test", "bt"}
X86_RMW = {"add", "sub", "inc", "dec", "and", "or", "xor", "neg", "not", "adc", "sbb"}
X86_ATOMIC = {"xadd", "xchg", "cmpxchg"}


def x86_access(ins, stack):
    """None, or (role, mnemonic, displacement, width) of an instruction
    that may touch bytes 0-3 of an object; width None if unknown."""
    parts = ins.split(None, 1)
    lock = parts[0] == "lock"
    if lock:
        parts = parts[1].split(None, 1)
    mn = parts[0]
    if mn.startswith(("lea", "nop", "prefetch")):
        return None  # no access
    ops = [o.lstrip("*") for o in (split_ops(parts[1]) if len(parts) > 1 else [])]
    ops = [re.sub(r"^%[c-gs]s:", "", o) for o in ops]
    mem = []
    for i, o in enumerate(ops):
        if "(" not in o or X86_RIP.match(o):
            continue
        m = X86_MEM.match(o)
        if not m:
            return ("unknown", mn, 0, None)  # a memory operand this script cannot read
        if m.group(2) not in stack or m.group(3):
            mem.append((i, m))
    if not mem:
        return ("atomic", "lock " + mn, None, None) if lock else None
    i, m = mem[0]
    disp = num(m.group(1))
    if m.group(3) or not m.group(2):
        return ("indexed", mn, disp, None)  # a register index: unplaced
    if disp >= 4:
        return None  # past m_rc; a negative one reaching it is caught below
    mz = re.match(r"^mov[sz]([bwl])([wlq])$", mn)
    if mz:
        width, role, base = X86_WIDTH[mz.group(1)], "load", mn
    elif mn[:-1] in X86_READ | X86_RMW | X86_ATOMIC | {"mov"} and mn[-1] in X86_WIDTH:
        width, base = X86_WIDTH[mn[-1]], mn[:-1]
        last = i == len(ops) - 1
        if lock or base in X86_ATOMIC:
            role = "atomic"
        elif base in X86_READ:
            role = "load"
        elif base == "mov":
            role = "store" if last else "load"
        else:
            role = "rmw" if last else "load"
    else:
        return ("unknown", ("lock " if lock else "") + mn, disp, None)
    if disp + width <= 0:
        return None
    return (role, ("lock " if lock else "") + mn, disp, width)


# AArch64 ---------------------------------------------------------------

A64_MEM = re.compile(r"\[(\w+)(?:,\s*#(-?(?:0x[0-9a-fA-F]+|\d+)))?\](!)?")
A64_MEM_REG = re.compile(r"\[(\w+),\s*[wx]\d+")
A64_REG = {"w": 4, "x": 8, "b": 1, "h": 2, "s": 4, "d": 8, "q": 16}


def a64_access(ins, stack):
    parts = ins.split(None, 1)
    mn = parts[0]
    rest = parts[1] if len(parts) > 1 else ""
    if mn in ("bl", "b") and rest.startswith("__aarch64_"):
        w = re.match(r"__aarch64_[a-z]+(\d+)_", rest)
        return ("atomic", "bl " + rest, 0, int(w.group(1)) if w else None)
    r = A64_MEM_REG.search(rest)
    if r and r.group(1) not in stack:
        return ("indexed", mn, 0, None)  # base plus a register: unplaced
    m = A64_MEM.search(rest)
    if "[" in rest and not m and not r:
        if re.search(r"\[\w+,\s*:lo12:[\w.$]+\]", rest):
            return None  # a global's page offset
        return ("unknown", mn, 0, None)  # a memory operand this script cannot read
    if not m or m.group(1) in stack or r:
        return None
    disp = num(m.group(2))
    if disp >= 4:
        return None
    ops = split_ops(rest[: m.start()])
    regs = [o for o in ops if re.match(r"^[wxbhsdq]\d+$|^[wx]zr$", o)]
    if not regs:
        return ("unknown", mn, disp, None)
    data = regs[-1] if re.match(r"^st[l]?xr", mn) or re.match(r"^(ld|st)[a-z]*(add|clr|eor|set|smax|smin|umax|umin)|^swp|^cas", mn) else regs[0]
    reg_w = A64_REG[data[0]] if data[0] in A64_REG else None
    if re.match(r"^(ld|st)(add|clr|eor|set|smax|smin|umax|umin)|^swp|^cas", mn):
        # LSE atomics: the size suffix (b, h) follows the ordering one (a, l, al)
        role, width = "atomic", {"b": 1, "h": 2}.get(mn[-1], reg_w)
    elif re.match(r"^(ldr|ldur|ldar|ldapr|ldxr|ldaxr|ldapur)(b|h|sb|sh|sw)?$", mn) or re.match(r"^(ldrs|ldurs)(b|h|w)$", mn):
        role = "load"
        width = {"b": 1, "h": 2, "w": 4}.get(mn[-1], reg_w) if mn.endswith(("b", "h", "sw")) else reg_w
    elif re.match(r"^(str|stur|stlr|stxr|stlxr|stlur)(b|h)?$", mn):
        role = "store"
        width = {"b": 1, "h": 2}.get(mn[-1], reg_w) if mn.endswith(("b", "h")) else reg_w
    elif re.match(r"^(ldp|stp|ldnp|stnp|ldpsw|ldxp|stxp|ldaxp|stlxp)$", mn):
        role = "load" if mn.startswith("ld") else "store"
        width = 2 * (4 if mn == "ldpsw" else (reg_w or 0)) or None
    else:
        return ("unknown", mn, disp, None)
    if disp + (width or 1) <= 0:
        return None
    return (role, mn, disp, width)


# --- the check ----------------------------------------------------------


def stack_regs(body, arch):
    """The registers that address the stack in this function: the stack
    pointer (and %rip), and the frame pointer only if the function sets
    it up as one."""
    if arch == "x86":
        fp = any(re.sub(r"\s+", " ", l) == "movq %rsp, %rbp" for l in body)
        return {"%rsp", "%esp", "%rip"} | ({"%rbp", "%ebp"} if fp else set())
    fp = any(re.match(r"^(mov\s+x29,\s*sp|add\s+x29,\s*sp,)", l) for l in body)
    return {"sp"} | ({"x29"} if fp else set())


def accesses(fns, arch):
    get = x86_access if arch == "x86" else a64_access
    out = {}
    for f, body in fns.items():
        stack = stack_regs(body, arch)
        out[f] = [(ins, ("unknown", ins.split()[0], 0, None) if ins.startswith(".") else get(ins, stack))
                  for ins in body if not is_label(ins)]
        out[f] = [(ins, a) for ins, a in out[f] if a]
    return out


def read_expected(path, label):
    """FILE's recorded differences under LABEL: function -> diff lines.
    Sections are `== LABEL FUNCTION` lines followed by the diff."""
    out, cur = {}, None
    for line in open(path).read().split("\n"):
        if line.startswith("== "):
            _, lab, f = line.split(" ", 2)
            cur = out.setdefault(f, []) if lab == label else None
        elif cur is not None and line:
            cur.append(line)
    return out


def main():
    arch, family, orig_s, patched_s = sys.argv[1:5]
    mode = sys.argv[5] if len(sys.argv) > 5 else None
    comment = "#" if arch == "x86" else "//"
    orig_f, patched_f = functions(orig_s, comment, arch), functions(patched_s, comment, arch)
    orig, patched = accesses(orig_f, arch), accesses(patched_f, arch)
    errs, fired, n = [], {}, 0
    fs = sorted(f for f in orig if f.startswith("f_"))
    if fs != sorted(f for f in patched if f.startswith("f_")) or len(fs) < 25:
        errs.append(f"the files define different or too few fixture functions: {sorted(set(orig) ^ set(patched))}, {len(fs)}")
    for f in sorted(set(orig) | set(patched)):
        if not f.startswith("f_"):
            for which, accs in (("orig", orig.get(f)), ("patched", patched.get(f))):
                if accs:
                    errs.append(f"{f} ({which}): m_rc accesses outside the fixture's functions: {[i for i, _ in accs]}")
            continue
        if f not in orig or f not in patched:
            continue
        for which, accs in (("orig", orig[f]), ("patched", patched[f])):
            if not accs:
                errs.append(f"{f} ({which}): no m_rc access found")
            for ins, (role, mn, disp, width) in accs:
                n += role != "indexed"
                if role == "indexed":
                    ok = INDEXED_OK.get((family, f))
                    if f not in LOOPS and not (ok and ok.match(re.sub(r"\s+", " ", ins))):
                        errs.append(f"{f} ({which}): an indexed access that may meet bytes 0-3 of an object: {ins}")
                elif role == "unknown" or width is None:
                    errs.append(f"{f} ({which}): unrecognised access to bytes 0-3 of an object: {ins}")
                elif f in FRESH and disp == 0 and width in (4, 8):
                    pass
                elif (disp, width) != (0, 4):
                    errs.append(f"{f} ({which}): not one access of the 32-bit m_rc word: {ins} (offset {disp}, {width} bytes)")
                elif f in LOOPS and role != "load":
                    errs.append(f"{f} ({which}): a loop that only reads m_rc writes it: {ins}")
        if f in LOOPS or f in FRESH:
            continue
        o = [(r, m) for _, (r, m, _, _) in orig[f] if r != "indexed"]
        p = [(r, m) for _, (r, m, _, _) in patched[f] if r != "indexed"]
        if o == p:
            continue
        used = []
        for norm in NORMS[(arch, family)]:
            o2 = norm(o)
            if o2 != o:
                used.append(norm.__name__)
            o = o2
        rel = RELATIONS[(arch, family)].get(f)
        if o == p:
            fired[f] = "+".join(used)
        elif rel and rel(o, p, arch):
            fired[f] = "+".join(used + [rel.__name__])
        else:
            errs.append(f"{f}: the m_rc accesses differ from the relaxed-atomic header's\n"
                        f"  orig:    {[i for i, _ in orig[f]]}\n  patched: {[i for i, _ in patched[f]]}")
    texts = ""
    if mode in ("--expect", "--record"):
        path, label = sys.argv[6], sys.argv[7]
        diffs = {f: text_diff(orig_f.get(f, []), patched_f.get(f, [])) for f in sorted(set(orig_f) | set(patched_f))}
        diffs = {f: d for f, d in diffs.items() if d}
        if mode == "--record":
            with open(path, "a") as out:
                for f, d in diffs.items():
                    out.write(f"== {label} {f}\n" + "\n".join(d) + "\n")
        else:
            want = read_expected(path, label)
            if not want:
                errs.append(f"{path} records nothing for {label}")
            for f in sorted(set(diffs) | set(want)):
                if diffs.get(f, []) != want.get(f, []):
                    errs.append(f"{f}: the code differs from the relaxed-atomic header's other than as {path} records for {label}\n"
                                + "\n".join(f"  got:  {l}" for l in diffs.get(f, [])) + "\n"
                                + "\n".join(f"  want: {l}" for l in want.get(f, [])))
            texts = f"; the code is the relaxed-atomic header's except for {len(want)} recorded differences"
    if errs:
        print("\n".join("rc-codegen: " + e for e in errs))
        sys.exit(1)
    known = " ".join(f"{f}:{r}" for f, r in sorted(fired.items())) or "none"
    part = "" if texts else f"; the loops' indexed stores unplaced ({', '.join(sorted(LOOPS))} partly checked)"
    print(f"{len(fs)} functions, {n} m_rc accesses, the weak property holds; access differences: {known}{texts}{part}")


if __name__ == "__main__":
    main()
