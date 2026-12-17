#!/usr/bin/env bash
# The source half of the forbidden-construct audit (PLAN.md, *Proofs*):
# no `sorry`, `axiom`, `opaque`, `@[extern]`, `@[implemented_by]` or
# `native_decide` in the Lean sources, outside the audit probe; and every
# Lean file starts with the licence header.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
status=0
files=$(git ls-files --cached --others --exclude-standard '*.lean' | grep -v '^core/probe/' | sort -u)
pattern='(^|[^A-Za-z_.])(sorry|axiom|opaque|native_decide|extern|implemented_by)([^A-Za-z_]|$)'
for f in $files; do
  # Strip comments (line and block) before matching.
  hits=$(python3 -I - "$f" "$pattern" <<'PY'
import re, sys
src = open(sys.argv[1]).read()
src = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), src, flags=re.S)
src = re.sub(r'--[^\n]*', '', src)
src = re.sub(r'"(\\.|[^"\\])*"', '""', src)
for i, line in enumerate(src.split('\n'), 1):
    if re.search(sys.argv[2], line):
        print(f"{sys.argv[1]}:{i}: {line.strip()}")
PY
)
  if [ -n "$hits" ]; then echo "$hits"; status=1; fi
  if [ "$(head -4 "$f")" != "$(printf '/-\nCopyright (c) 2026 Lean FRO, LLC.\nReleased under the Apache License 2.0; see LICENSE and NOTICE.\n-/')" ]; then
    echo "$f: missing the licence header"; status=1
  fi
done
[ $status = 0 ] && echo "audit: $(echo "$files" | wc -l) files clean"
exit $status
