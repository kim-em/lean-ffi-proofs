#!/usr/bin/env bash
# The source half of the forbidden-construct audit (PLAN.md, *Proofs*):
# no `sorry`, `axiom`, `opaque`, `@[extern]`, `@[implemented_by]` or
# native evaluation in the Lean sources outside the audit probe, and the
# licence header on every Lean file (scripts/audit_source.py). Fails if it
# cannot list or scan the sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
# NUL-delimited, so that paths are literal (no `core.quotePath` quoting).
git ls-files -z --cached --others --exclude-standard '*.lean' > /dev/null ||
  { echo "audit: cannot list the sources"; exit 2; }
# The package's sources, outside the audit probe (the untrusted
# `deriving LeanRepr` handler in derive/ included); the checking tools in
# tools/ get the header check only.
mapfile -d '' -t files < <(git ls-files -z --cached --others --exclude-standard '*.lean' |
  grep -zv '^probe/' | grep -zv '^tools/' | LC_ALL=C sort -zu)
mapfile -d '' -t tools < <(git ls-files -z --cached --others --exclude-standard '*.lean' |
  grep -zE '^tools/' | LC_ALL=C sort -zu)
[ "${#files[@]}" -gt 0 ] || { echo "audit: no Lean sources found"; exit 2; }
python3 -I scripts/audit_source.py "${files[@]}"
if [ "${#tools[@]}" -gt 0 ]; then python3 -I scripts/audit_source.py --header-only "${tools[@]}"; fi
echo "audit: ${#files[@]} package files clean, ${#tools[@]} tool files with headers"
