# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The source half of the forbidden-construct audit (PLAN.md, *Proofs*).

Usage: python3 -I scripts/audit_source.py [--header-only | --port] FILE...

With `--header-only` (for the checking tools in scripts/, whose strings
name the forbidden constructs), only the licence header is checked. With
`--port` (for the copies of lean4's big-number proofs in verif/), the
files are scanned in full but carry the copy's attribution header
instead of the licence header: only its first two lines are checked
here, and scripts/check_copies.py checks the whole header and the rest
of each file against the upstream one.

Lexes each Lean file and drops comments (with nesting). It recognises
string literals (including raw strings r"..." / r#"..."#) and character
literals only so that comment markers inside them do not start comments.
Their contents are still scanned, which is conservative: an interpolated
string's terms are code. It reports these forbidden tokens: `sorry`,
`axiom`, `opaque`, `native_decide`, `native` (for `+native` and
`(config := { native := true })`), `extern`, `implemented_by`,
`ofReduceBool`, `reduceBool`, `bv_decide`, `bv_check` and their `?` forms
(whose proofs rest on an axiom standing for a native evaluation), and,
outside `--port`, `set_option autoImplicit` and `set_option
relaxedAutoImplicit` (only the copies' library sets them, in
lakefile.toml). Also checks the licence header. Exits 1 on any finding,
2 on a lexing error (an unterminated comment or string).
"""
import re
import sys

PORT_HEADER = "/-\nCopied from leanprover/lean4 (https://github.com/leanprover/lean4), the file\n"
HEADER = "/-\nCopyright (c) 2026 Lean FRO, LLC.\nReleased under the Apache License 2.0; see LICENSE and NOTICE.\n-/\n"
FORBIDDEN = re.compile(
    r"(?<![A-Za-z0-9_.'!?])(sorry|axiom|opaque|native_decide|native|extern|implemented_by|ofReduceBool|reduceBool"
    r"|bv_decide\??|bv_check\??)(?![A-Za-z0-9_'!?])")
# outside the copies (whose library sets them), the implicit-binder options
# may not be set in a source either (`set_option`; a mere mention is allowed)
OPTIONS = re.compile(r"(?<![A-Za-z0-9_.'!?])set_option\s+(?:(autoImplicit|relaxedAutoImplicit)(?![A-Za-z0-9_.'!?])"
                     r"|«(autoImplicit|relaxedAutoImplicit)»)")


def ident_char(c):
    """A character that continues an identifier (so a following `'` is a
    prime, not a character literal). Unicode letters count; Unicode
    brackets and symbols such as `⟨` do not."""
    return c.isalnum() or c in "_'!?."


class LexError(Exception):
    pass


def strip(src):
    """Replace comments and character literals by spaces, keeping newlines."""
    out = []
    i, n = 0, len(src)

    def blank(s):
        return "".join("\n" if c == "\n" else " " for c in s)

    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(src[i:j])); i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while depth > 0:
                if j >= n:
                    raise LexError(f"unterminated comment at offset {i}")
                if src.startswith("/-", j):
                    depth += 1; j += 2
                elif src.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            out.append(blank(src[i:j])); i = j
        elif c == "r" and (i == 0 or not ident_char(src[i - 1])) and re.match(r'r#*"', src[i:]):
            hashes = re.match(r'r(#*)"', src[i:]).group(1)
            close = '"' + hashes
            j = src.find(close, i + 2 + len(hashes))
            if j < 0:
                raise LexError(f"unterminated raw string at offset {i}")
            j += len(close)
            out.append(src[i:j]); i = j
        elif c == '"':
            j = i + 1
            while True:
                if j >= n:
                    raise LexError(f"unterminated string at offset {i}")
                if src[j] == "\\":
                    j += 2
                elif src[j] == '"':
                    j += 1; break
                else:
                    j += 1
            out.append(src[i:j]); i = j
        elif c == "'" and (i == 0 or not ident_char(src[i - 1])):
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", src[i:])
            if m:
                out.append(blank(m.group(0))); i += len(m.group(0))
            else:
                out.append(c); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


def main(files):
    header_only = bool(files) and files[0] == "--header-only"
    port = bool(files) and files[0] == "--port"
    if header_only or port:
        files = files[1:]
    header = PORT_HEADER if port else HEADER
    status = 0
    if not files:
        print("audit: no files given", file=sys.stderr)
        return 2
    for f in files:
        src = open(f, encoding="utf-8").read()
        if not src.startswith(header):
            what = "the port's attribution header" if port else "the licence header"
            print(f"{f}: missing {what}"); status = max(status, 1)
        if header_only:
            continue
        try:
            code = strip(src)
        except LexError as e:
            print(f"{f}: {e}"); return 2
        for k, line in enumerate(code.split("\n"), 1):
            for m in FORBIDDEN.finditer(line):
                print(f"{f}:{k}: forbidden `{m.group(0)}`"); status = max(status, 1)
        if not port:
            for m in OPTIONS.finditer(code):
                k = code.count("\n", 0, m.start()) + 1
                print(f"{f}:{k}: forbidden `set_option {m.group(1) or m.group(2)}` (only the copies' library sets it)")
                status = max(status, 1)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
