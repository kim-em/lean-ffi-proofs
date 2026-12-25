#!/usr/bin/env bash
# The source half of the forbidden-construct audit (PLAN.md, *Proofs*):
# no `sorry`, `axiom`, `opaque`, `@[extern]`, `@[implemented_by]` or
# native evaluation in the Lean sources outside the audit probe (the
# fixtures' scalar ABI `@[extern]` declarations aside), and the licence
# header on every Lean file but the copies of lean4's big-number proofs
# in verif/, which carry their attribution header instead
# (scripts/audit_source.py --port; scripts/check_copies.py checks it). Fails if it
# cannot list or scan the sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
# NUL-delimited, so that paths are literal (no `core.quotePath` quoting),
# and listed once, into a file, so that a failed listing fails the audit.
lst=$(mktemp -p /var/tmp audit-list.XXXXXX); trap 'rm -f "$lst"' EXIT
git ls-files -z --cached --others --exclude-standard '*.lean' > "$lst" ||
  { echo "audit: cannot list the sources"; exit 2; }
# The package's sources, outside the audit probe (the untrusted
# `deriving LeanRepr` handler in derive/ included); the checking tools in
# tools/ get the header check only. The fixture sources in fixtures/ are
# scanned whole except for one form of line: fixtures/Values.lean, in no
# library (`scripts/fixtures.sh` compiles it alone with `lean -c`),
# declares the scalar ABI's `@[extern]` C functions, each exactly
# `@[extern "lom_fx_ext_t"] opaque fxExt_t : T → T`, and those lines are
# blanked in a copy that is scanned instead. Byte-wise (`LC_ALL=C`): in a
# UTF-8 locale, grep would take a path with an invalid UTF-8 byte for
# binary and drop it, and sort could merge two distinct paths.
mapfile -d '' -t files < <(LC_ALL=C grep -zvE '^(probe|tools|fixtures|verif)/' "$lst" | LC_ALL=C sort -zu)
mapfile -d '' -t port < <(LC_ALL=C grep -zE '^verif/' "$lst" | LC_ALL=C sort -zu)
mapfile -d '' -t tools < <(LC_ALL=C grep -zE '^tools/' "$lst" | LC_ALL=C sort -zu)
mapfile -d '' -t fixtures < <(LC_ALL=C grep -zE '^fixtures/' "$lst" | LC_ALL=C sort -zu)
[ "${#files[@]}" -gt 0 ] || { echo "audit: no Lean sources found"; exit 2; }
python3 -I scripts/audit_source.py "${files[@]}"
[ "${#port[@]}" -eq 6 ] || { echo "audit: ${#port[@]} files under verif/, expected the 6 copies"; exit 2; }
python3 -I scripts/audit_source.py --port "${port[@]}"
if [ "${#tools[@]}" -gt 0 ]; then python3 -I scripts/audit_source.py --header-only "${tools[@]}"; fi
if [ "${#fixtures[@]}" -gt 0 ]; then
  fx=$(mktemp -d -p /var/tmp audit-fixtures.XXXXXX); trap 'rm -f "$lst"; rm -rf "$fx"' EXIT
  python3 -I - "$fx" "${fixtures[@]}" <<'PY'
import re, sys
ext = re.compile(r'@\[extern "lom_fx_ext_(\w+)"\] opaque fxExt_\1 : (\w+) → \2')
for i, f in enumerate(sys.argv[2:]):
    lines = open(f, encoding="utf-8").read().split("\n")
    out = ["" if ext.fullmatch(l) else l for l in lines]
    open(f"{sys.argv[1]}/{i}.lean", "w", encoding="utf-8").write("\n".join(out))
PY
  n=${#fixtures[@]}; copies=()
  for ((i = 0; i < n; i++)); do copies+=("$fx/$i.lean"); done
  python3 -I scripts/audit_source.py "${copies[@]}" ||
    { echo "audit: in ${fixtures[*]}"; exit 1; }
fi
echo "audit: ${#files[@]} package files, ${#port[@]} copied files and ${#fixtures[@]} fixture files clean, ${#tools[@]} tool files with headers"
