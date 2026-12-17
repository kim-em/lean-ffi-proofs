#!/usr/bin/env bash
# The source half of the forbidden-construct audit (PLAN.md, *Proofs*):
# no `sorry`, `axiom`, `opaque`, `@[extern]`, `@[implemented_by]` or
# native evaluation in the Lean sources outside the audit probe, and the
# licence header on every Lean file (scripts/audit_source.py). Fails if it
# cannot list or scan the sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
listing=$(git ls-files --cached --others --exclude-standard '*.lean') || { echo "audit: cannot list the sources"; exit 2; }
# The packages' sources, outside the audit probe (the untrusted
# `deriving LeanRepr` handler in core/derive/ included); the checking
# tools in core/tools/ get the header check only.
mapfile -t files < <(grep -E '^(core|c)/' <<<"$listing" | grep -v '^core/probe/' | grep -v '^core/tools/' | sort -u)
mapfile -t tools < <(grep -E '^core/tools/' <<<"$listing" | sort -u)
[ "${#files[@]}" -gt 0 ] || { echo "audit: no Lean sources found"; exit 2; }
python3 -I scripts/audit_source.py "${files[@]}"
if [ "${#tools[@]}" -gt 0 ]; then python3 -I scripts/audit_source.py --header-only "${tools[@]}"; fi
echo "audit: ${#files[@]} package files clean, ${#tools[@]} tool files with headers"
