#!/usr/bin/env bash
# The closure fixtures (decision 26 b′, stage 3): compile
# fixtures/Closures.lean with the pinned `lean -c`, instrument the C it
# emits (scripts/closures.py: fixtures/closures_shim.h after lean.h, and
# every closure's code wrapped to log its calls), link it with the
# driver fixtures/closures.c and the toolchain's runtime (its allocator
# wrapped at link time), run the driver, and check every logged call of
# a closure's code with `closurecheck`. What is proved and what these
# fixtures supply is split into five claims, each with what accepts it
# and the mutants below that it must kill:
#   C1 reach: every function or datum a code reaches by name is compiled
#      Lean code of the same object, a traced wrapper, or a lean.h helper
#      that only reads. Accepted by the symbol check of the linked object
#      (below); kills an inserted runtime extern, a writing lean.h helper,
#      a freeing runtime extern, lean.h's forced-inline lean_inc, a
#      lean_apply_1 and a named function called through
#      a cast, in a code and in a function a code calls. Trusted: the C
#      compiler and binutils, and the pinned EmitC calling only by name
#      (a call through a pointer read from data names no symbol).
#   C2 replay: an accepted call's reconstructed states are a legal run
#      whose end satisfies `CallPost`. Proved (CallCheck.lean:
#      `CS.step_sound`, `CS.run_sound`, `callPost_ok_of_check`,
#      `callPost_abort_of_check`); the checker's rejections kill
#      ret-wrong, arg-missing, count-low, keep-twice, mt-count, freeing,
#      hidden-free, store-entry, store-outside, slot-unset, no-end,
#      panic-continues, call-after-end and the panic under a policy
#      without panics.
#   C3 observation: each fixture's calls are logged with their
#      arguments, captures' counts and steps as pinned below, and at
#      every snapshot the observed bytes of every tracked region are the
#      replayed ones. Accepted by closurecheck with 0 failures and the
#      pins; kills inc-count, drop-op, dup-op, rc-byte, entry-write,
#      alloc-hidden, mem-omitted, no-snaps, trailing, unread, keep-write,
#      store-missing and the panic that returns. Trusted: the shim's
#      wrappers and the driver's tracer, the link-time wrappers of
#      mi_malloc, mi_free and mi_free_size (the runtime's own allocations
#      and frees, as the link sees them: not those inside mimalloc's own
#      translation unit), and the sampling: bytes are compared at the
#      helpers only, and an entry object's only up to its data size (not
#      a string's unused capacity).
#   C4 out of memory: where the allocator returns null to the runtime,
#      its own check ends the process (`INTERNAL PANIC: out of memory`,
#      status 1) after a legal prefix, at the observed request, which is
#      the helper's; on both allocation paths, one after an earlier
#      allocation succeeded. Accepted by the OOM loop below; kills
#      oom-zero, oom-size and oom-released (a release not right after a
#      return; a runtime without the null
#      check would fault on the null block, not exit 1 with the
#      diagnostic; not run as a mutant). Trusted: mimalloc's arena API (an exhausted heap
#      confined to its own arena returns null) and alloc_tls.h's
#      lean_g_tls.
#   C5 reserved block: the exclusive over-applied closure's block
#      (apply_oversat's, `OverCall`'s retired block) is live at entry,
#      its bytes unchanged at every snapshot of the first body call, and
#      freed with its size right after the return (`FreeRetired`).
#      Accepted by closurecheck on over, over_other and oom 1; kills
#      reserved-write, reserved-unreleased, reserved-size and
#      reserved-dead. Trusted: the driver naming the block it
#      over-applies, and the free wrapper.
# Each fixture's trusted base is named where fixtures/closures.c runs it.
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
want="l_clKeep___boxed l_clNest l_clPanic___boxed l_clSel l_mkConst___lam__0 l_mkId___redArg___lam__0___boxed l_mkPair___redArg___lam__0 l_mkScal___lam__0 l_mkTwo___redArg___lam__0"
[ "$(echo $names)" = "$want" ] || { echo "closures: the codes wrapped are $(echo $names), not $want"; exit 1; }
flags=(-std=gnu17 -fPIC -O1 -DNDEBUG -Wall -Werror -I"$tc/include" -Ifixtures)
# Claim C1, what the codes reach: the instrumented C is compiled once,
# at -O0 with lean.h's forced inlining turned off (-Dalways_inline=unused,
# so every lean.h helper stays a function of its own) and with a
# section per function and per datum, and that object is the one linked.
# Keeping only the sections the codes' bodies reach (ld -r --gc-sections
# from NAME___lom_impl) and the symbols their relocations need, every
# function or datum a code can reach by name is a symbol of the result:
# one the emitted C defines (a compiled Lean name, `l_` or `_l_`), a
# lean.h helper (`lean_`), or one defined elsewhere (undefined here). The
# last two must be on the allowlists below: the shim's wrappers and the
# tracer (fixtures/closures.c), and lean.h helpers that only read.
# Trusted: the C compiler and binutils, and the pinned EmitC calling
# functions only by name (a closure through lean_apply_*), so an
# indirect call does not occur in the codes.
# The wrappers, each traced, and the tracer's entry and exit (a code may
# return a closure whose code is a wrapped one); lean_nat_big_eq, the big
# case of lean_nat_dec_eq, reads its arguments only (the BigNum row).
UNDEF_OK="lom_inc_ref_n lom_inc_ref lom_inc_n lom_inc lom_dec_ref lom_dec lom_alloc_ctor lom_alloc_closure
  lom_panic_fn lom_panic_fn_borrowed lom_ctor_set lom_closure_set lom_unsigned_to_nat lom_enter lom_exit
  lean_nat_big_eq"
# lean.h's helpers the codes reach, each a read of its arguments
# (lean_nat_dec_eq and lean_nat_eq compare, a big case through
# lean_nat_big_eq).
LEANH_OK="lean_box lean_is_scalar lean_to_string lean_string_size lean_string_utf8_byte_size
  lean_nat_dec_eq lean_nat_eq"
audit() { # OBJ: the symbols outside both lists that the codes reach
  local roots=() n
  for n in $names; do
    nm "$1" | grep -qx "[0-9a-f]* T ${n}___lom_impl" || { echo "no-body:${n}"; return; }
    roots+=(-u "${n}___lom_impl")
  done
  ld -r --gc-sections "${roots[@]}" -o "$work/codes.o" "$1"
  objcopy --strip-unneeded "$work/codes.o" "$work/codes-u.o"
  { nm -u "$work/codes-u.o" | awk '{print "U", $2}'; nm --defined-only "$work/codes.o" | awk '{print "D", $3}'; } |
    while read -r k s; do
      case "$k:$s" in
        D:l_*|D:_l_*) ;;
        D:lean_*) grep -qwF -- "$s" <<<"$LEANH_OK" || echo "$s" ;;
        U:*) grep -qwF -- "$s" <<<"$UNDEF_OK" || echo "$s" ;;
        *) echo "$s" ;;
      esac
    done | sort -u | tr '\n' ' '
}
audit_flags=("${flags[@]}" -O0 -Dalways_inline=unused -ffunction-sections -fdata-sections -Wno-unused-label
  -Wno-unused-but-set-variable -Wno-unused-function -Werror=implicit-function-declaration)
"$cc" "${audit_flags[@]}" -c "$work/ClosuresT.c" -o "$work/ClosuresT.o"
bad=$(audit "$work/ClosuresT.o")
[ -z "$bad" ] || { echo "closures: the codes reach $bad, which the trace does not account for"; exit 1; }
# C1's mutants: each untraced reach, inserted before the last return of
# a code (l_clSel, its second branch) or of a function a code calls
# (l_clKeep, under l_clKeep___boxed), must be named: an extern of the
# runtime, a lean.h helper that writes, a runtime extern that frees, an application
# through lean_apply_*, a named function called through a cast, and
# lean.h's forced-inline lean_inc itself (named only while forced
# inlining is off).
for fn in l_clSel l_clKeep; do
  for form in 'lean_mark_mt(VAR);|lean_mark_mt' 'lean_ctor_set_tag(VAR, 0);|lean_ctor_set_tag' \
              'lean_free_object(VAR);|lean_free_object' 'VAR = lean_apply_1(VAR, VAR);|lean_apply_1' \
              '((void (*)(lean_object*))lean_mark_persistent)(VAR);|lean_mark_persistent' \
              '#undef lean_inc\nlean_inc(VAR);|lean_inc'; do
    python3 -I - "$work/ClosuresT.c" "$fn" "${form%%|*}" "$work/bad.c" <<'PY2'
import re, sys
src, fn, stmt, dst = sys.argv[1:]
L = open(src).read().split("\n")
i = next(k for k, l in enumerate(L) if re.match(rf"LEAN_EXPORT lean_object\* {fn}(___lom_impl)?\(.*\)\{{$", l))
depth, j, last = 0, i, None
while True:
    depth += L[j].count("{") - L[j].count("}")
    if L[j].startswith("return "): last = j
    if depth == 0 and j > i: break
    j += 1
var = re.match(r"return (\w+);", L[last]).group(1)
L.insert(last, stmt.replace("VAR", var).replace("\\n", "\n"))
open(dst, "w").write("\n".join(L))
PY2
    "$cc" "${audit_flags[@]}" -c "$work/bad.c" -o "$work/bad.o"
    out=$(audit "$work/bad.o")
    grep -qw -- "${form#*|}" <<<"$out" ||
      { echo "closures self-test: ${form%%|*} in $fn was not named: [$out]"; exit 1; }
  done
done
"$cc" "${flags[@]}" -c fixtures/closures.c -o "$work/closures.o"
"$tc/bin/leanc" "$work/ClosuresT.o" "$work/closures.o" -Wl,--wrap=mi_free -Wl,--wrap=mi_free_size \
  -Wl,--wrap=mi_malloc -Wl,--wrap=lean_alloc_small_object_core -o "$work/closures"
lake build closurecheck >/dev/null
check=.lake/build/bin/closurecheck

env -u LEAN_ABORT_ON_PANIC "$work/closures" run > "$work/run.txt"
out=$("$check" "$work/run.txt") || { echo "$out"; exit 1; }
summary=$(grep "^closurecheck: [0-9]* calls" <<<"$out")
echo "$summary"
grep -q "^closurecheck: 12 calls (12 returns, 0 aborts), .*, 0 failures$" <<<"$summary" ||
  { echo "closures: expected 12 returning calls"; exit 1; }
# Each fixture's calls and their steps, with what each retain, drop and
# publication is of (@I the call's argument I, @new a block it
# allocated), and then the stores the code made (at their offsets), so
# that a fixture that stops exercising its case (a branch, the capture
# passed, the closure returned) or loses a traced store fails here.
cat > "$work/steps.want" <<'EOF'
steps: identity l_mkId___redArg___lam__0___boxed: retain@0x1 drop@0
steps: alloc l_mkPair___redArg___lam__0: retain@0x1 alloc24 init init publish@new store@new+8 store@new+16
steps: scalar_capture l_mkScal___lam__0: alloc24 init init publish@new store@new+8 store@new+16
steps: heap_capture_exclusive l_mkConst___lam__0: alloc24 init init publish@new store@new+8 store@new+16
steps: heap_capture_shared l_mkConst___lam__0: alloc24 init init publish@new store@new+8 store@new+16
steps: under l_mkTwo___redArg___lam__0: alloc24 init init publish@new store@new+8 store@new+16
steps: over l_clSel: drop@1 alloc32 init init publish@new store@new+24
steps: over l_clKeep___boxed: retain@1x1 drop@1 drop@0
steps: over_other l_clSel: drop@0 alloc32 init init publish@new store@new+24
steps: over_other l_clKeep___boxed: retain@1x1 drop@1 drop@0
steps: nest l_clNest: retain@1x2 alloc24 init init alloc24 init init publish@new publish@new store@new+8 store@new+16 store@new+8 store@new+16
steps: panic_returns l_clPanic___boxed: drop@0
EOF
diff <(grep "^steps: " <<<"$out") "$work/steps.want" ||
  { echo "closures: the fixtures' calls are not the expected ones"; exit 1; }
# The calls' arguments, against the driver's kept objects (in the order
# it made them): the heap capture is the first argument of its code, a
# scalar capture the tagged scalar 7; and the capture's count at entry
# shows the path the application took (2: the exclusive closure freed and
# its reference passed on; 3: the shared closure, kept by the driver,
# still holding one, and the runtime's increment passed on; 3 too for the
# over-application: the driver's reference, the shared closure's, which
# the driver still keeps, and the one moved from the retired closure;
# 2 in oom 1, with no shared closure alive). The
# exclusive over-applied closure's block is reserved during its first
# call (and only then), and released after it.
cat > "$work/args.py" <<'PY'
import sys
mode, path = sys.argv[1], sys.argv[2]
calls, fx = [], None
for l in open(path).read().split("\n"):
    w = l.split(" ")
    if w[0] == "fixture": fx = w[1]
    elif w[0] == "call": calls.append({"fx": fx, "args": [], "keeps": [], "rc": {}})
    elif w[0] in ("arg", "keep"): calls[-1][w[0] + "s"].append(int(w[1], 16))
    elif w[0] == "obj": calls[-1]["rc"][int(w[1], 16)] = int.from_bytes(bytes.fromhex(w[4][:8]), "little")
    elif w[0] == "reserved": calls[-1]["reserved"] = calls[-1].get("reserved", 0) + 1
ks = calls[0]["keeps"] if calls else []
if mode == "run":
    s, a, b, c, e, msg = ks
    want = {("identity", 0): [s], ("alloc", 0): [s], ("scalar_capture", 0): [2 * 7 + 1, s],
            ("heap_capture_exclusive", 0): [c, s], ("heap_capture_shared", 0): [c, s],
            ("under", 0): [a, b], ("over", 0): [c, a], ("over", 1): [c, b],
            ("over_other", 0): [e, a], ("over_other", 1): [a, b], ("nest", 0): [1, s],
            ("panic_returns", 0): [msg, 2 * 5 + 1]}
    rcs = {("heap_capture_exclusive", 0): (c, 2), ("heap_capture_shared", 0): (c, 3), ("over", 0): (c, 3)}
    res = {("over", 0), ("over_other", 0)}
elif mode == "oom1":
    c, a, b, s = ks
    want, rcs, res = {("oom", 0): [c, a]}, {("oom", 0): (c, 2)}, {("oom", 0)}
elif mode == "oom2":
    c, a, b, s = ks
    want, rcs, res = {("oom", 0): [1, s]}, {}, set()
else:
    msg, = ks
    want, rcs, res = {("panic", 0): [msg, 2 * 0 + 1]}, {}, set()
seen = {}
for cl in calls:
    k = (cl["fx"], seen.get(cl["fx"], 0)); seen[cl["fx"]] = k[1] + 1
    if want.get(k) != cl["args"]:
        sys.exit(f"closures: call {k} has the arguments {cl['args']}, not {want.get(k)}")
    if k in rcs and cl["rc"].get(rcs[k][0]) != rcs[k][1]:
        sys.exit(f"closures: call {k}'s capture has the count {cl['rc'].get(rcs[k][0])} at entry, not {rcs[k][1]}")
    if cl.get("reserved", 0) != (1 if k in res else 0):
        sys.exit(f"closures: call {k} has {cl.get('reserved', 0)} reserved blocks")
if len(calls) != len(want): sys.exit(f"closures: {len(calls)} calls, not {len(want)}")
PY
python3 -I "$work/args.py" run "$work/run.txt"

# Out of memory where the runtime receives the allocator's result, with
# the over-applied closure's block reserved at the call's first
# allocation (lean_alloc_object's mi_malloc returns null), and at nest's
# second allocation, after its first (the small-object allocator's theap
# returns null inside lean_alloc_small_object_core): each time the
# runtime's own check calls lean_internal_panic_out_of_memory, which
# reports it and exits with 1, and closurecheck accepts the prefix and
# the refused request, the helper's.
while IFS='|' read -r k fn size prefix; do
  set +e
  env -u LEAN_ABORT_ON_PANIC "$work/closures" oom "$k" > "$work/oom$k.txt" 2> "$work/oom$k.err"; st=$?
  set -e
  [ "$st" = 1 ] && grep -qx "INTERNAL PANIC: out of memory" "$work/oom$k.err" ||
    { echo "closures: out of memory at allocation $k ended with status $st"; cat "$work/oom$k.err"; exit 1; }
  grep -q "^end oom " "$work/oom$k.txt" || { echo "closures: no refused request at allocation $k"; exit 1; }
  out=$("$check" "$work/oom$k.txt") || { echo "$out"; exit 1; }
  grep -q "^closurecheck: oom $fn ends in out of memory at $size bytes$" <<<"$out" ||
    { echo "closures: the out-of-memory end at allocation $k was not checked"; echo "$out"; exit 1; }
  grep -q "^closurecheck: 1 calls (0 returns, 1 aborts), .*, 0 failures$" <<<"$out" ||
    { echo "$out"; exit 1; }
  grep -qx "steps: oom $fn: $prefix" <<<"$out" || { echo "closures: the out-of-memory prefix at $k"; echo "$out"; exit 1; }
  python3 -I "$work/args.py" "oom$k" "$work/oom$k.txt"
done <<'OOM'
1|l_clSel|32|drop@1
2|l_clNest|24|retain@1x2 alloc24 init init store@new+8 store@new+16
OOM

# A terminal panic (lean_set_exit_on_panic: lean_panic_fn prints the
# message and exits with 1; no backtrace), permitted only by a policy
# that allows panics.
set +e
env -u LEAN_ABORT_ON_PANIC LEAN_BACKTRACE=0 "$work/closures" panic > "$work/panic.txt" 2> "$work/panic.err"; st=$?
set -e
[ "$st" = 1 ] && grep -q "boom" "$work/panic.err" ||
  { echo "closures: the panic ended with status $st"; cat "$work/panic.err"; exit 1; }
out=$("$check" --panics "$work/panic.txt") || { echo "$out"; exit 1; }
grep -q "^closurecheck: panic l_clPanic___boxed ends in a panic$" <<<"$out" ||
  { echo "closures: the panic end was not checked"; echo "$out"; exit 1; }
grep -qx "steps: panic l_clPanic___boxed: " <<<"$out" || { echo "closures: the panic's prefix"; echo "$out"; exit 1; }
python3 -I "$work/args.py" panic "$work/panic.txt"
if out=$("$check" "$work/panic.txt" 2>&1); then
  echo "closures self-test: a panic was accepted under a policy without panics"; exit 1
fi
grep -q "^closurecheck: panic [^ ]* record [0-9]*: a terminal panic under a policy without panics" <<<"$out" ||
  { echo "closures self-test: a panic without the policy was rejected for another reason"; echo "$out"; exit 1; }

# A panic that returns its default: lean_panic_fn_borrowed allocates
# inside the call as it formats the message, which the replay does not
# account for.
env -u LEAN_ABORT_ON_PANIC LEAN_BACKTRACE=0 "$work/closures" panic-returns > "$work/pret.txt" 2>/dev/null
grep -qx "op panic returned" "$work/pret.txt" && grep -q "^op panic alloc " "$work/pret.txt" ||
  { echo "closures: the panic that returns logged no allocation, or no return"; exit 1; }
if out=$("$check" --panics "$work/pret.txt" 2>&1); then
  echo "closures: a panic that returns was accepted"; exit 1
fi
grep -q "panic_returns_default l_clPanic___boxed record [0-9]*: a panic followed by more than the snapshot at the exit" <<<"$out" ||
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
if name == "inc-count":       # a retain by 1 logged as by 2
    i = first(r"op inc \w+ 1$"); L[i] = L[i][:-1] + "2"
elif name == "drop-op":       # a logged drop removed
    del L[first(r"op dec \w+$")]
elif name == "dup-op":        # a drop logged twice, with its snapshot
    i = first(r"op dec \w+$"); j = i + 2
    while L[j].startswith("mem "): j += 1
    L[j:j] = L[i:j]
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
elif name == "no-snaps":      # a call without its snapshots
    s, e = fixture("identity"), fixture("alloc")
    L[s:e] = [l for l in L[s:e] if not (l == "snap" or l.startswith("mem "))]
elif name == "trailing":      # a record after the return
    i = first(r"ret "); L.insert(i + 1, "op hidden free 1000")
elif name == "unread":        # a tracked byte not read
    i = first(r"mem ", fixture("identity")); m = L[i].split(); L[i] = f"mem {m[1]} --{m[2][2:]}"
elif name == "keep-write":    # a write to an object the driver holds, not an argument
    s = fixture("identity"); args = set()
    for l in L[s:first(r"snap", s)]:
        if l.startswith("arg "): args.add(l.split()[1])
    k = next(l.split()[1] for l in L[s:first(r"snap", s)] if l.startswith("keep ") and l.split()[1] not in args)
    i = first(rf"mem {k} ", first(r"op dec ", s))
    m = L[i].split(); L[i] = f"mem {m[1]} {m[2][:-4]}{(int(m[2][-4:-2], 16) ^ 1):02x}{m[2][-2:]}"
elif name == "count-low":     # an entry count below the references it must cover
    s = fixture("identity"); a = L[first(r"arg ", s)].split()[1]
    i = first(rf"obj {a} ", s); m = L[i].split(); L[i] = " ".join(m[:4] + ["01000000" + m[4][8:]])
elif name == "store-entry":   # a store into an argument
    s = fixture("alloc"); a = L[first(r"arg ", s)].split()[1]
    L.insert(first(r"op alloc ", s), f"op store {a} 8")
elif name == "store-missing": # a block's slots written without a logged store
    L[:] = [l for l in L if not l.startswith("op store ")]
elif name == "keep-twice":    # the driver's reference counted once for two keeps
    s = fixture("identity"); a = L[first(r"arg ", s)].split()[1]
    i = first(rf"keep {a}$", s); L.insert(i, L[i])
elif name == "mt-count":      # a multi-threaded count at entry
    s = fixture("identity"); a = L[first(r"arg ", s)].split()[1]
    i = first(rf"obj {a} ", s); m = L[i].split(); L[i] = " ".join(m[:4] + ["ffffffff" + m[4][8:]])
elif name == "panic-continues": # a terminal panic's trace that goes on to return
    i = first(r"panic$"); r = L[first(r"arg ")].split()[1]
    j = i + 1
    while j < len(L) and (L[j] == "snap" or L[j].startswith("mem ")): j += 1
    L.insert(j, f"ret {r}")
elif name == "oom-zero":      # a refused request of no bytes
    i = first(r"end oom "); L[i] = "end oom 0 0"
elif name == "oom-size":      # the allocator refused another size than the helper asked
    i = first(r"end oom "); m = L[i].split(); L[i] = f"end oom {m[2]} 20"
elif name == "oom-released":  # the reserved block released though the process ended
    i = first(r"end oom "); a = L[first(r"reserved ")].split()[1]; L.insert(i + 1, f"released {a} 20")
elif name == "reserved-write": # the reserved block written during the call
    s = fixture("over"); a = L[first(r"reserved ", s)].split()[1]
    i = first(rf"mem {a} ", first(r"op ", s)); m = L[i].split()
    L[i] = f"mem {a} {m[2][:16]}{int(m[2][16:18], 16) ^ 1:02x}{m[2][18:]}"
elif name == "reserved-unreleased": # the reserved block not freed after the call
    del L[first(r"released ", fixture("over"))]
elif name == "reserved-size": # the reserved block freed with another size
    i = first(r"released ", fixture("over")); m = L[i].split(); L[i] = f"released {m[1]} 28"
elif name == "reserved-dead": # the reserved block no longer an exclusive closure at the call
    s, e = fixture("over"), fixture("over_other"); a = L[first(r"reserved ", s)].split()[1]
    for i in range(s, e):
        m = L[i].split()
        if m[:2] == ["reserved", a]: L[i] = " ".join(m[:3] + ["02" + m[3][2:]])
        if m[:2] == ["mem", a]: L[i] = f"mem {a} 02{m[2][2:]}"
elif name == "call-after-end": # a call after the one that ended the process
    s = first(r"call "); L += L[s:] + [""]
elif name == "slot-unset":    # the block holds its final bytes from its allocation on, no store logged
    s, e = fixture("alloc"), fixture("scalar_capture")
    p = L[first(r"op alloc ", s)].split()[2]
    final = [l for l in L[s:e] if l.startswith(f"mem {p} ")][-1]
    L[s:e] = [final if l.startswith(f"mem {p} ") else l for l in L[s:e] if not l.startswith("op store ")]
elif name == "store-outside": # a store past the end of the block
    i = first(r"op store ", fixture("alloc")); m = L[i].split(); L[i] = f"op store {m[2]} 18"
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
inc-count|identity [^ ]* record [0-9]+: byte [0-9]+ is 3, the replayed state's \(some 4\)
drop-op|identity [^ ]* record [0-9]+: byte [0-9]+ is 2, the replayed state's \(some 3\)
dup-op|identity [^ ]* record [0-9]+: byte [0-9]+ is 2, the replayed state's \(some 1\)
freeing|identity [^ ]* record [0-9]+: a drop that frees [0-9]+ is not replayed
ret-wrong|alloc [^ ]* record [0-9]+: the return of [0-9]+ does not hold exactly its reference
rc-byte|identity [^ ]* record [0-9]+: byte [0-9]+ is 4, the replayed state's \(some 3\)
entry-write|identity [^ ]* record [0-9]+: byte [0-9]+ is 110, the replayed state's \(some 111\)
alloc-hidden|alloc [^ ]* record [0-9]+: the snapshot has an untracked region
mem-omitted|alloc [^ ]* record [0-9]+: the snapshot omits the region
arg-missing|heap_capture_exclusive [^ ]* record [0-9]+: publish at [0-9]+: the rules reject
no-end|panic_returns [^ ]*: the call did not end
hidden-free|identity [^ ]* record [0-9]+: the runtime's free 1000 inside the call
no-snaps|identity [^ ]* record [0-9]+: an operation without a snapshot before and after it
trailing|identity [^ ]* record [0-9]+: a return without a snapshot before it, or not the call's last record
unread|identity [^ ]* record [0-9]+: byte [0-9]+ of a tracked region not read
keep-write|identity [^ ]* record [0-9]+: byte [0-9]+ is [0-9]+, the replayed state's
count-low|identity [^ ]*: the count 1 at [0-9]+ is below the 2 references the entry assumes
store-entry|alloc [^ ]* record [0-9]+: a store into [0-9]+, which is not an unpublished block
store-outside|alloc [^ ]* record [0-9]+: a store at offset 24 of the 24-byte block at [0-9]+
reserved-write|over [^ ]* record [0-9]+: byte [0-9]+ is [0-9]+, the replayed state's
reserved-unreleased|over l_clSel: the reserved blocks \[.*\] are released as \[\]
reserved-size|over l_clSel: the reserved blocks \[.*\] are released as \[.*some 40.*\]
reserved-dead|over l_clSel: the reserved block at [0-9]+ is not a live exclusive closure of its size
slot-unset|alloc [^ ]* record [0-9]+: the slot at offset 8 of the block at [0-9]+ is published without a store into it
store-missing|alloc [^ ]* record [0-9]+: byte [0-9]+ of the block at [0-9]+ changed without a store into it
keep-twice|identity [^ ]*: the count 2 at [0-9]+ is below the 3 references the entry assumes
mt-count|identity [^ ]*: a multi-threaded count at [0-9]+, outside the fixtures' domain
MUTATIONS
while IFS='|' read -r src m flag want; do
  python3 -I "$work/mutate.py" "$work/$src" "$m" "$work/mut.txt"
  cmp -s "$work/$src" "$work/mut.txt" && { echo "closures self-test: the mutation $m changed nothing"; exit 1; }
  if out=$("$check" $flag "$work/mut.txt" 2>&1); then
    echo "closures self-test: the mutation $m was not rejected"; exit 1
  fi
  grep -Eq "^closurecheck: $want" <<<"$out" ||
    { echo "closures self-test: the mutation $m was rejected for another reason"; echo "$out"; exit 1; }
  nmut=$((nmut + 1))
done <<'MUTATIONS'
panic.txt|panic-continues|--panics|panic [^ ]* record [0-9]+: a panic followed by more than the snapshot at the exit
oom1.txt|call-after-end||oom [^ ]*: a call after one that ended the process
oom1.txt|oom-zero||oom [^ ]* record [0-9]+: out of memory at a request of 0 bytes
oom2.txt|oom-size||oom [^ ]* record [0-9]+: the allocator refused 32 bytes, the helper requested 24
oom1.txt|oom-released||.*a release not right after a return
MUTATIONS
echo "closures self-test: closurecheck rejects each of $nmut corrupted traces, a panic without a policy allowing it, and a panic that returns"
