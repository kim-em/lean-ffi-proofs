# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The source half of the forbidden-construct audit (PLAN.md, *Proofs*).

Usage: python3 -I scripts/audit_source.py FILE...

Lexes each Lean file, dropping comments (with nesting), string literals
(including raw strings r"..." / r#"..."#) and character literals, and
reports forbidden tokens in what remains: `sorry`, `axiom`, `opaque`,
`native_decide`, `+native`, `extern`, `implemented_by`, `ofReduceBool`,
`reduceBool`. Also checks the licence header. Exits 1 on any finding,
2 on a lexing error (an unterminated comment or string).
"""
import re
import sys

HEADER = "/-\nCopyright (c) 2026 Lean FRO, LLC.\nReleased under the Apache License 2.0; see LICENSE and NOTICE.\n-/\n"
FORBIDDEN = re.compile(
    r"(?<![A-Za-z0-9_.'!?])(sorry|axiom|opaque|native_decide|extern|implemented_by|ofReduceBool|reduceBool)(?![A-Za-z0-9_'!?])"
    r"|\+native(?![A-Za-z0-9_])")
IDENT = re.compile(r"[A-Za-z0-9_'!?.\u00C0-\U0010FFFF]")


class LexError(Exception):
    pass


def strip(src):
    """Replace comments and literals by spaces, keeping newlines."""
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
        elif c == "r" and (i == 0 or not IDENT.match(src[i - 1])) and re.match(r'r#*"', src[i:]):
            hashes = re.match(r'r(#*)"', src[i:]).group(1)
            close = '"' + hashes
            j = src.find(close, i + 2 + len(hashes))
            if j < 0:
                raise LexError(f"unterminated raw string at offset {i}")
            j += len(close)
            out.append(blank(src[i:j])); i = j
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
            out.append(blank(src[i:j])); i = j
        elif c == "'" and (i == 0 or not IDENT.match(src[i - 1])):
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", src[i:])
            if m:
                out.append(blank(m.group(0))); i += len(m.group(0))
            else:
                out.append(c); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


def main(files):
    status = 0
    if not files:
        print("audit: no files given", file=sys.stderr)
        return 2
    for f in files:
        src = open(f, encoding="utf-8").read()
        if not src.startswith(HEADER):
            print(f"{f}: missing the licence header"); status = max(status, 1)
        try:
            code = strip(src)
        except LexError as e:
            print(f"{f}: {e}"); return 2
        for k, line in enumerate(code.split("\n"), 1):
            for m in FORBIDDEN.finditer(line):
                print(f"{f}:{k}: forbidden `{m.group(0)}`"); status = max(status, 1)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
