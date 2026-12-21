#!/usr/bin/env bash
# The closure fixtures (decision 26 b′, stage 3): compile
# fixtures/Closures.lean with the pinned `lean -c`, instrument the C it
# emits (scripts/closures.py: fixtures/closures_shim.h after lean.h, and
# every closure's code wrapped to log its calls), link it with the driver
# fixtures/closures.c and the toolchain's runtime (its allocator wrapped
# at link time to log allocations and frees the trace does not account
# for), run the driver, and check every logged call of a closure's code
# against the operation rules with `closurecheck`: on returns, on an
# out-of-memory end (a simulated failure of the call's first allocation)
# and on a terminal panic (`LEAN_ABORT_ON_PANIC`). Then check that
# `closurecheck` rejects a panic that returns (the runtime formats the
# message inside the call), and corrupted traces.
#
# Compiled as scripts/fixtures.sh compiles its fixtures: the host C
# compiler ($CC, default cc), GNU C17, -DNDEBUG.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
tc=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
[ -n "$tc" ] || tc=$(dirname "$(dirname "$(elan which lean)")")
cc=${CC:-cc}
work=$(mktemp -d -p /var/tmp lean-object-model-closures.XXXXXX); trap 'rm -rf "$work"' EXIT
(cd fixtures && TMPDIR="$work" "$tc/bin/lean" -c "$work/Closures.c" Closures.lean)
names=$(python3 -I scripts/closures.py "$work/Closures.c" "$work/ClosuresT.c")
# The codes the closures point to: the builders' lambdas and partial
# applications, and the closure one code returns.
want="l_clKeep___boxed l_clPanic___boxed l_clSel l_mkConst___lam__0 l_mkId___redArg___lam__0___boxed l_mkPair___redArg___lam__0 l_mkScal___lam__0 l_mkTwo___redArg___lam__0"
[ "$(echo $names)" = "$want" ] || { echo "closures: the codes wrapped are $(echo $names), not $want"; exit 1; }
flags=(-std=gnu17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -Ifixtures)
# The emitted C's own warnings (unused labels and variables) are not the
# fixtures'; an undeclared function (an untraced primitive the shim
# renames) is an error.
"$cc" "${flags[@]}" -Wno-unused-label -Wno-unused-but-set-variable -Wno-unused-function \
  -Werror=implicit-function-declaration -c "$work/ClosuresT.c" -o "$work/ClosuresT.o"
"$cc" "${flags[@]}" -c fixtures/closures.c -o "$work/closures.o"
"$tc/bin/leanc" "$work/ClosuresT.o" "$work/closures.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size \
  -Wl,--wrap=mi_malloc -Wl,--wrap=lean_alloc_small_object_core -o "$work/closures"
lake build closurecheck >/dev/null
check=.lake/build/bin/closurecheck

env -u LEAN_ABORT_ON_PANIC "$work/closures" run > "$work/run.txt"
out=$("$check" "$work/run.txt") || { echo "$out"; exit 1; }
summary=$(grep "^closurecheck: [0-9]* calls" <<<"$out")
echo "$summary"
grep -q "^closurecheck: 11 calls (11 returns, 0 aborts), .*, 0 failures$" <<<"$summary" ||
  { echo "closures: expected 11 returning calls"; exit 1; }
for k in retain drop alloc init publish; do
  grep -q " [1-9][0-9]* $k" <<<"$summary" || { echo "closures: no $k step replayed"; exit 1; }
done

# Out of memory at the call's first allocation.
if "$work/closures" oom 1 > "$work/oom.txt" 2> "$work/oom.err"; then
  echo "closures: the simulated out of memory did not end the process"; exit 1
fi
out=$("$check" "$work/oom.txt") || { echo "$out"; exit 1; }
grep -q "^closurecheck: oom l_mkConst___lam__0 ends in out of memory at 24 bytes$" <<<"$out" ||
  { echo "closures: the out-of-memory end was not checked"; echo "$out"; exit 1; }
grep -q "^closurecheck: 1 calls (0 returns, 1 aborts), .*, 0 failures$" <<<"$out" ||
  { echo "$out"; exit 1; }

# A terminal panic, permitted only by a policy that allows panics.
# (lean_panic_fn aborts: no core file, and the shell's report of the
# signal discarded)
if { (ulimit -c 0; LEAN_ABORT_ON_PANIC=1 "$work/closures" panic > "$work/panic.txt" 2> "$work/panic.err"); } 2>/dev/null; then
  echo "closures: the panic did not end the process"; exit 1
fi
grep -q "boom" "$work/panic.err" || { echo "closures: the panic printed no message"; exit 1; }
out=$("$check" --panics "$work/panic.txt") || { echo "$out"; exit 1; }
grep -q "^closurecheck: panic l_clPanic___boxed ends in a panic$" <<<"$out" ||
  { echo "closures: the panic end was not checked"; echo "$out"; exit 1; }
if "$check" "$work/panic.txt" >/dev/null 2>&1; then
  echo "closures self-test: a panic was accepted under a policy without panics"; exit 1
fi

# A panic that returns its default: lean_panic_fn_borrowed allocates
# inside the call, which the replay does not account for.
env -u LEAN_ABORT_ON_PANIC "$work/closures" panic-returns > "$work/pret.txt" 2>/dev/null
if out=$("$check" --panics "$work/pret.txt" 2>&1); then
  echo "closures: a panic that returns was accepted"; exit 1
fi
grep -q "panic_returns_default l_clPanic___boxed record [0-9]*: the runtime's alloc" <<<"$out" ||
  { echo "closures: a panic that returns was rejected for another reason"; echo "$out"; exit 1; }

# Corrupted traces: each must be rejected.
cat > "$work/mutate.py" <<'PY'
import re, sys
src, name, dst = sys.argv[1], sys.argv[2], sys.argv[3]
L = open(src).read().split("\n")
def first(pat, start=0):
    for i in range(start, len(L)):
        if re.match(pat, L[i]): return i
    sys.exit(f"mutate: no line {pat}")
def fixture(f): return first(rf"fixture {f}$")
if name == "inc-count":       # a retain by 2 logged as by 1
    i = first(r"op inc \w+ 1$"); L[i] = L[i][:-1] + "2"
elif name == "drop-op":       # a logged drop removed
    del L[first(r"op dec \w+$")]
elif name == "dup-op":        # a drop logged twice
    i = first(r"op dec \w+$"); L.insert(i, L[i])
elif name == "freeing":       # a drop that frees
    i = first(r"op dec \w+$"); L[i] += " free"
elif name == "ret-wrong":     # the allocating call returns its argument
    s = fixture("alloc"); a = L[first(r"arg ", s)].split()[1]; i = first(r"ret ", s); L[i] = "ret " + a
elif name == "rc-byte":       # a count byte after a retain
    i = first(r"mem ", first(r"op inc ")); m = L[i].split(); b = int(m[2][:2], 16)
    L[i] = f"mem {m[1]} {(b + 1) % 256:02x}{m[2][2:]}"
elif name == "entry-write":   # an entry object's data written between operations
    i = first(r"mem ", first(r"snap", fixture("identity")))
    m = L[i].split(); L[i] = f"mem {m[1]} {m[2][:-4]}{(int(m[2][-4:-2], 16) ^ 1):02x}{m[2][-2:]}"
elif name == "alloc-hidden":  # an allocation not logged
    del L[first(r"op alloc ")]
elif name == "mem-omitted":   # a region missing from a snapshot
    del L[first(r"mem ", first(r"op alloc "))]
elif name == "arg-missing":   # a capture's reference not passed
    s = fixture("heap_capture_exclusive"); del L[first(r"arg ", s)]
elif name == "no-end":        # a call that does not end
    i = max(j for j in range(len(L)) if L[j].startswith("ret ")); del L[i]
elif name == "hidden-free":   # the runtime frees inside a call
    i = first(r"op inc "); L.insert(i, "op hidden free 1000")
else:
    sys.exit(f"mutate: no mutation {name}")
open(dst, "w").write("\n".join(L))
PY
nmut=0
# each mutation and the rejection it must get, named here independently
# of the executable
while IFS='|' read -r m want; do
  python3 -I "$work/mutate.py" "$work/run.txt" "$m" "$work/mut.txt"
  cmp -s "$work/run.txt" "$work/mut.txt" && { echo "closures self-test: the mutation $m changed nothing"; exit 1; }
  if out=$("$check" "$work/mut.txt" 2>&1); then
    echo "closures self-test: the mutation $m was not rejected"; exit 1
  fi
  grep -Eq "^closurecheck: $want" <<<"$out" ||
    { echo "closures self-test: the mutation $m was rejected for another reason"; echo "$out"; exit 1; }
  nmut=$((nmut + 1))
done <<'MUTATIONS'
inc-count|identity [^ ]* record 3: byte [0-9]+ is 4, the replayed state's \(some 5\)
drop-op|identity [^ ]* record 5: byte [0-9]+ is 3, the replayed state's \(some 4\)
dup-op|identity [^ ]* record 7: byte [0-9]+ is 3, the replayed state's \(some 2\)
freeing|identity [^ ]* record 5: a drop that frees [0-9]+ is not replayed
ret-wrong|alloc [^ ]* record 8: the return of [0-9]+ does not hold exactly its reference
rc-byte|identity [^ ]* record 3: byte [0-9]+ is 5, the replayed state's \(some 4\)
entry-write|identity [^ ]* record 1: byte [0-9]+ is 110, the replayed state's \(some 111\)
alloc-hidden|alloc [^ ]* record 5: the snapshot has an untracked region
mem-omitted|alloc [^ ]* record 6: the snapshot omits the region
arg-missing|heap_capture_exclusive [^ ]* record 5: publish at [0-9]+: the rules reject
no-end|panic_returns [^ ]*: the call did not end
hidden-free|identity [^ ]* record 2: the runtime's free 1000 inside the call
MUTATIONS
sed 's/^end oom 18$/end oom 0/' "$work/oom.txt" > "$work/mut.txt"
cmp -s "$work/oom.txt" "$work/mut.txt" && { echo "closures self-test: the oom mutation changed nothing"; exit 1; }
if out=$("$check" "$work/mut.txt" 2>&1); then
  echo "closures self-test: out of memory at 0 bytes was not rejected"; exit 1
fi
grep -q "^closurecheck: oom [^ ]* record 2: out of memory at a request of 0 bytes" <<<"$out" ||
  { echo "closures self-test: out of memory at 0 bytes was rejected for another reason"; echo "$out"; exit 1; }
nmut=$((nmut + 1))
echo "closures self-test: closurecheck rejects each of $nmut corrupted traces, a panic without a policy allowing it, and a panic that returns"
