#!/usr/bin/env bash
# The closure fixtures (the operation rules' third stage): compile
# fixtures/Closures.lean with the pinned `lean -c`, instrument the C it
# emits (scripts/closures.py: fixtures/closures_shim.h after lean.h, and
# every closure's code wrapped to log its calls), link it with the
# driver fixtures/closures.c and the toolchain's runtime (its allocator
# wrapped at link time), run the driver, and check every logged call of
# a closure's code with `closurecheck`. What is proved and what these
# fixtures supply is split into ten claims, each with what accepts it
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
#      ret-wrong, arg-missing, count-low, keep-twice, mt-count,
#      hidden-free, store-entry, store-outside, slot-unset, no-end,
#      panic-continues, call-after-end and the panic under a policy
#      without panics.
#   C3 observation: each fixture's calls are logged with their
#      arguments, captures' counts and steps as pinned below, and at
#      every snapshot the observed bytes of every tracked region are the
#      replayed ones, but a slot moved out and not yet set (F3), which
#      must still hold its old word. Accepted by closurecheck with 0 failures and the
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
#   F1 freeing drop: a lean_dec_ref (lean_dec), or the compiler's
#      lean_dec_ref_known, of a count of 1 replays as `DropBy decRef`'s
#      freeing arm: the blocks the allocator frees inside it are exactly
#      the deletion's, each with its size where the free passes one (the
#      runtime frees constructors unsized), and a field with another
#      reference survives with one fewer (`deletion_of_B`,
#      `deletionBytes_of`). Accepted on chain_freed (a list freed down
#      its chain, its shared element surviving), drop_moved and
#      known_freed, known_survivor, known_shared (lean_dec_ref_known:
#      freeing, freeing with a surviving field, not freeing); kills
#      freed-missing, freed-extra, freed-size, freed-zero,
#      survivor-count, survivor-freed, known-survivor-count and
#      known-shared-freed. Trusted: C3's free wrappers seeing every free
#      (one inside mimalloc's own translation unit would be missed); the
#      order of the frees inside one helper is not recorded.
#   F2 explicit free: lean_del_object (EmitC's `del`, a reset object not
#      reused) replays as `free`, its slots' references coming out as
#      the call's. Accepted on free; kills free-other, free-shared,
#      free-unlogged and free-used. Trusted: lean_del_object (a
#      constructor's lean_free_small_object, its fields left) is
#      CallRules' `free`, and C3's free wrappers. The pinned EmitC emits no free of a
#      raw block, so `freeRaw` has no fixture.
#   F3 exclusive reuse: on lean_is_exclusive, a slot whose reference the
#      code moves out and drops, or stores into a reused constructor,
#      before overwriting the slot is replayed as a write of a tagged
#      scalar at that first use (byte-equivalent to the point it leaves
#      the slot), one overwritten first through the overwrite, and lean_ctor_set and
#      lean_ctor_set_tag on the reused object as `write` steps meeting
#      `InPlace`. Accepted on write_exclusive, drop_moved and set_tag;
#      kills write-unlogged, moved-changed, moved-unset, store-unowned,
#      store-kind and tag-unlogged. Trusted: ExpandResetReuse's emitted
#      C (the lean_is_exclusive test before the reuse).
#   F4 shared fallback: when lean_is_exclusive fails, the original is not
#      written: a fresh allocation and a drop that does not free.
#      Accepted on write_shared; kills write-shared (the exclusive path
#      on a count of 2) and write-into-shared (a store into the shared
#      original while the call holds it). Trusted: as F3.
#   F5 live storage: after a free, its block is no longer compared.
#      Accepted with F1 and F2; kills freed-listed. Trusted: the tracer
#      removing a region at its free.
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
# clKnown's drop of its known constructor is the compiler's
# lean_dec_ref_known (the known_* fixtures exercise it)
# (not piped into grep -q: under pipefail, awk's SIGPIPE when grep exits
# early would fail the test)
known=$(awk '/^LEAN_EXPORT lean_object\* l_clKnown___redArg\(.*\{$/ {p = 1; next} /^LEAN_EXPORT/ {p = 0} p' "$work/Closures.c")
grep -q "^lean_dec_ref_known(v_x_[0-9]*_, 1);$" <<<"$known" ||
  { echo "closures: the compiler no longer emits lean_dec_ref_known for clKnown"; exit 1; }
# The codes the closures point to: the builders' lambdas and partial
# applications, and the closure one code returns.
want="l_clDel___boxed l_clFlip l_clKeep___boxed l_clKnown l_clNest l_clPanic___boxed l_clSel l_clSnd l_clSwap l_mkConst___lam__0 l_mkId___redArg___lam__0___boxed l_mkLen___redArg___lam__0___boxed l_mkPair___redArg___lam__0 l_mkScal___lam__0 l_mkTwo___redArg___lam__0"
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
  lom_panic_fn lom_panic_fn_borrowed lom_ctor_set lom_closure_set lom_ctor_set_tag lom_del_object lom_dec_ref_known
  lom_unsigned_to_nat lom_enter lom_exit lean_nat_big_eq"
# lean.h's helpers the codes reach, each a read of its arguments
# (lean_nat_dec_eq and lean_nat_eq compare, a big case through
# lean_nat_big_eq).
LEANH_OK="lean_box lean_unbox lean_is_scalar lean_to_string lean_string_size lean_string_utf8_byte_size
  lean_nat_dec_eq lean_nat_eq lean_to_ctor lean_ctor_obj_cptr lean_ctor_get lean_ptr_tag lean_obj_tag
  lean_is_st lean_internal_get_rc lean_is_exclusive"
audit() { # OBJ: the symbols outside both lists that the codes reach
  local roots=() n syms
  syms=$(nm "$1")
  for n in $names; do
    grep -qx "[0-9a-f]* T ${n}___lom_impl" <<<"$syms" || { echo "no-body:${n}"; return; }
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
  for form in 'lean_mark_mt(VAR);|lean_mark_mt' 'lean_ctor_set_uint8(VAR, 8, 0);|lean_ctor_set_uint8' \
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
grep -q "^closurecheck: 21 calls (21 returns, 0 aborts), .*, 0 failures$" <<<"$summary" ||
  { echo "closures: expected 21 returning calls"; exit 1; }
# Each fixture's calls and their steps, with what each retain, drop and
# publication is of (@I the call's argument I, @new a block it
# allocated), and then the stores the code made (at their offsets), so
# that a fixture that stops exercising its case (a branch, the capture
# passed, the closure returned) or loses a traced store fails here.
cat > "$work/steps.want" <<'EOF'
steps: identity l_mkId___redArg___lam__0___boxed: retain@0x1 drop@0
steps: alloc l_mkPair___redArg___lam__0: retain@0x1 alloc24 init init init publish@new store@new+8=@0 store@new+16=@0
steps: scalar_capture l_mkScal___lam__0: alloc24 init init init publish@new store@new+8=@0 store@new+16=@1
steps: heap_capture_exclusive l_mkConst___lam__0: alloc24 init init init publish@new store@new+8=@0 store@new+16=@1
steps: heap_capture_shared l_mkConst___lam__0: alloc24 init init init publish@new store@new+8=@0 store@new+16=@1
steps: under l_mkTwo___redArg___lam__0: alloc24 init init init publish@new store@new+8=@1 store@new+16=@0
steps: over l_clSel: drop@1 alloc32 init init publish@new store@new+24=@0
steps: over l_clKeep___boxed: retain@1x1 drop@1 drop@0
steps: over_other l_clSel: drop@0 alloc32 init init publish@new store@new+24=@1
steps: over_other l_clKeep___boxed: retain@1x1 drop@1 drop@0
steps: nest l_clNest: retain@1x2 alloc24 init init init alloc24 init init init publish@new publish@new store@new+8=@1 store@new+16=@1 store@new+8=@new store@new+16=@1
steps: panic_returns l_clPanic___boxed: drop@0
steps: chain_freed l_mkLen___redArg___lam__0___boxed: dropFree@0
steps: write_exclusive l_clSwap: write@1 write@1 write@1 store@1+16=@k1 store@1+8=@k2
steps: write_shared l_clSwap: retain@k2x1 retain@k1x1 drop@1 alloc24 init init init publish@new store@new+8=@k2 store@new+16=@k1
steps: drop_moved l_clSnd: write@1 dropFree@o2 retain@k0x1 write@1 store@1+16=@k0
steps: set_tag l_clFlip: write@1 tag@1=1
steps: free l_clDel___boxed: free@2 drop@k2 drop@k4 retain@1x1 drop@1
steps: known_freed l_clKnown: dropFree@2 alloc24 init init init publish@new store@new+8=@0 store@new+16=@1
steps: known_survivor l_clKnown: dropFree@2 alloc24 init init init publish@new store@new+8=@0 store@new+16=@1
steps: known_shared l_clKnown: drop@2 alloc24 init init init publish@new store@new+8=@0 store@new+16=@1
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
N = "new"  # an object the driver built for the call and keeps no reference to
K = "kept"  # one it built and keeps a reference to
if mode == "run":
    s, a, b, c, e, msg = ks
    want = {("identity", 0): [s], ("alloc", 0): [s], ("scalar_capture", 0): [2 * 7 + 1, s],
            ("heap_capture_exclusive", 0): [c, s], ("heap_capture_shared", 0): [c, s],
            ("under", 0): [a, b], ("over", 0): [c, a], ("over", 1): [c, b],
            ("over_other", 0): [e, a], ("over_other", 1): [a, b], ("nest", 0): [1, s],
            ("panic_returns", 0): [msg, 2 * 5 + 1],
            ("chain_freed", 0): [N], ("write_exclusive", 0): [1, N], ("write_shared", 0): [1, K],
            ("drop_moved", 0): [1, N], ("set_tag", 0): [1, N], ("free", 0): [1, N, N],
            ("known_freed", 0): [1, e, N], ("known_survivor", 0): [1, e, N], ("known_shared", 0): [1, e, K]}
    # counts at entry, of a kept object or of an argument (by its index):
    # the pairs reused or freed in place are exclusive, the shared one not,
    # and the chain's shared element s has its two references from it
    rcs = {("heap_capture_exclusive", 0): [(c, 2)], ("heap_capture_shared", 0): [(c, 3)],
           ("over", 0): [(c, 3)], ("chain_freed", 0): [(0, 1), (s, 3)], ("write_exclusive", 0): [(1, 1)],
           ("write_shared", 0): [(1, 2)], ("drop_moved", 0): [(1, 1)], ("set_tag", 0): [(1, 1)],
           ("free", 0): [(2, 1)], ("known_freed", 0): [(2, 1)], ("known_survivor", 0): [(2, 1), (s, 2)],
           ("known_shared", 0): [(2, 2)]}
    res = {("over", 0), ("over_other", 0)}
elif mode == "oom1":
    c, a, b, s = ks
    want, rcs, res = {("oom", 0): [c, a]}, {("oom", 0): [(c, 2)]}, {("oom", 0)}
elif mode == "oom2":
    c, a, b, s = ks
    want, rcs, res = {("oom", 0): [1, s]}, {}, set()
else:
    msg, = ks
    want, rcs, res = {("panic", 0): [msg, 2 * 0 + 1]}, {}, set()
seen = {}
for cl in calls:
    k = (cl["fx"], seen.get(cl["fx"], 0)); seen[cl["fx"]] = k[1] + 1
    w = want.get(k)
    if w is None or len(w) != len(cl["args"]) or any(
            (y in cl["keeps"] or y % 2 == 1) if x == N else (y not in cl["keeps"]) if x == K else x != y
            for x, y in zip(w, cl["args"])):
        sys.exit(f"closures: call {k} has the arguments {cl['args']}, not {w}")
    for who, n in rcs.get(k, []):
        q = cl["args"][who] if who < len(cl["args"]) else who
        if cl["rc"].get(q) != n:
            sys.exit(f"closures: call {k}'s object {q} has the count {cl['rc'].get(q)} at entry, not {n}")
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
2|l_clNest|24|retain@1x2 alloc24 init init init store@new+8=@1 store@new+16=@1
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
elif name == "freed-missing": # a block of the deletion not freed
    s = fixture("chain_freed"); i = first(r"op freed ", s)
    while L[i + 1].startswith("op freed "): i += 1
    del L[i]
elif name == "freed-extra":   # a drop that does not free frees
    i = first(r"op dec \w+$", fixture("identity")); L.insert(i + 1, f"op freed {L[i].split()[2]} 0")
elif name == "freed-size":    # a block freed with another size
    i = first(r"op freed \w+ [1-9a-f]", fixture("chain_freed")); m = L[i].split()
    L[i] = f"op freed {m[2]} {int(m[3], 16) + 1:x}"
elif name == "survivor-count": # the count a deletion leaves a survivor
    s = fixture("chain_freed"); a = L[first(r"keep ", s)].split()[1]
    i = first(rf"mem {a} ", first(r"op freed ", s)); m = L[i].split()
    L[i] = f"mem {m[1]} 02{m[2][2:]}"
elif name == "write-unlogged": # a reused object's slots written without a logged store
    s, e = fixture("write_exclusive"), fixture("write_shared")
    L[s:e] = [l for l in L[s:e] if not l.startswith("op store ")]
elif name == "write-shared":  # an in-place write of an object the call does not hold alone
    s, e = fixture("write_exclusive"), fixture("write_shared")
    a = [l for l in L[s:e] if l.startswith("arg ")][1].split()[1]
    for i in range(s, e):
        m = L[i].split()
        if m[:2] == ["obj", a]: L[i] = " ".join(m[:4] + ["02" + m[4][2:]])
        if m[:2] == ["mem", a]: L[i] = f"mem {a} 02{m[2][2:]}"
elif name == "freed-zero":    # a sized free given the size 0
    i = first(r"op freed \w+ [1-9a-f]", fixture("chain_freed")); m = L[i].split()
    L[i] = f"op freed {m[2]} 0"
elif name == "moved-changed": # a moved-out slot written without a logged store
    s = fixture("drop_moved"); a = [l for l in L[s:] if l.startswith("arg ")][1].split()[1]
    i = first(rf"mem {a} ", first(r"op dec ", s)); m = L[i].split()
    L[i] = f"mem {a} {m[2][:32]}{int(m[2][32:34], 16) ^ 1:02x}{m[2][34:]}"
elif name == "store-unowned": # a store of a reference the call does not hold, later overwritten
    s = fixture("write_exclusive"); i = first(r"op store ", s); m = L[i].split()
    k = L[first(r"keep ", s)].split()[1]
    L.insert(i, f"op store {m[2]} 10 {k} ctor")
elif name == "store-kind":    # lean_closure_set into a reused constructor
    i = first(r"op store ", fixture("write_exclusive")); m = L[i].split()
    L[i] = " ".join(m[:5] + ["closure"])
elif name == "moved-unset":   # a field moved out of a reused object and never set
    s, e = fixture("drop_moved"), fixture("set_tag")
    a = [l for l in L[s:e] if l.startswith("arg ")][1].split()[1]
    old = next(l for l in L[s:e] if l.startswith(f"obj {a} ")).split()[4][32:48]
    L[s:e] = [l for l in L[s:e] if not l.startswith("op store ")]
    for i in range(s, fixture("set_tag")):
        if L[i].startswith(f"mem {a} "): m = L[i].split(); L[i] = f"mem {a} {m[2][:32]}{old}{m[2][48:]}"
elif name == "tag-unlogged":  # a tag set without a logged store
    del L[first(r"op tag ", fixture("set_tag"))]
elif name == "free-other":    # lean_del_object freeing another block
    i = first(r"op freed ", first(r"op free ", fixture("free"))); m = L[i].split()
    L[i] = f"op freed {int(m[2], 16) + 8:x} {m[3]}"
elif name == "free-shared":   # a free of an object the call does not hold alone
    s = fixture("free"); a = [l for l in L[s:] if l.startswith("arg ")][2].split()[1]
    for i in range(s, len(L)):
        m = L[i].split()
        if m[:2] == ["obj", a]: L[i] = " ".join(m[:4] + ["02" + m[4][2:]])
        if m[:2] == ["mem", a]: L[i] = f"mem {a} 02{m[2][2:]}"
elif name == "survivor-freed": # the field that survives the drop logged as freed
    s = fixture("known_survivor"); k = L[first(r"keep ", s)].split()[1]
    i = first(r"op freed ", s); L.insert(i + 1, f"op freed {k} 20")
elif name == "known-survivor-count": # the survivor's count left unchanged by the drop
    s = fixture("known_survivor"); k = L[first(r"keep ", s)].split()[1]
    before = next(l for l in L[s:] if l.startswith(f"obj {k} ")).split()[4][:8]
    i = first(rf"mem {k} ", first(r"op freed ", s)); m = L[i].split()
    L[i] = f"mem {k} {before}{m[2][8:]}"
elif name == "freed-listed":  # a freed block's bytes still in the next snapshot
    s = fixture("known_freed"); i = first(r"op freed ", s); p = L[i].split()[2]
    old = [l for l in L[s:i] if l.startswith(f"mem {p} ")][-1]
    j = first(r"snap$", i); L.insert(j + 1, old)
elif name == "known-shared-freed": # the shared arm of lean_dec_ref_known freeing
    s = fixture("known_shared"); i = first(r"op dec ", s); L.insert(i + 1, f"op freed {L[i].split()[2]} -")
elif name == "free-unlogged": # lean_del_object's free not logged as a free
    del L[first(r"op free ", fixture("free"))]
elif name == "free-used":     # the freed object retained after its free
    s = fixture("free"); i = first(r"op free ", s); a = L[i].split()[2]
    j = first(r"snap$", i + 1); k = j + 1
    while L[k].startswith("mem "): k += 1
    L[k:k] = [f"op inc {a} 1"] + L[j:k]
elif name == "write-into-shared": # a store into the shared original, while the call holds it
    s = fixture("write_shared"); k = [l for l in L[s:] if l.startswith("arg ")][1].split()[1]
    i = first(rf"op dec {k}$", s); j = max(x for x in range(s, i) if L[x] == "snap"); L.insert(j, f"op store {k} 8 1 ctor")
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
    L.insert(first(r"op alloc ", s), f"op store {a} 8 1 ctor")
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
    i = first(r"op store ", fixture("alloc")); m = L[i].split(); L[i] = f"op store {m[2]} 18 {m[4]} {m[5]}"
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
freed-missing|chain_freed [^ ]* record [0-9]+: the allocator freed \[[0-9, ]+\], the replayed step \[[0-9, ]+\]
freed-extra|identity [^ ]* record [0-9]+: the allocator freed \[[0-9]+\], the replayed step \[\]
freed-size|chain_freed [^ ]* record [0-9]+: the block at [0-9]+ freed with the size [0-9]+
survivor-count|chain_freed [^ ]* record [0-9]+: byte [0-9]+ is 2, the replayed state's \(some 1\)
write-unlogged|write_exclusive [^ ]* record [0-9]+: byte [0-9]+ is [0-9]+, the replayed state's
write-shared|write_exclusive [^ ]* record [0-9]+: a store into [0-9]+, which is shared
freed-zero|chain_freed [^ ]* record [0-9]+: the block at [0-9]+ freed with the size 0
moved-changed|drop_moved [^ ]* record [0-9]+: the slot at offset 16 of [0-9]+, moved out, does not hold its old word
store-unowned|write_exclusive [^ ]* record [0-9]+: the store at [0-9]+: the rules reject
store-kind|write_exclusive [^ ]* record [0-9]+: a store at offset [0-9]+ of the constructor at [0-9]+, not one of its fields
moved-unset|drop_moved [^ ]* record [0-9]+: the slots \[.*\] moved out of objects and never set
tag-unlogged|set_tag [^ ]* record [0-9]+: byte [0-9]+ is 1, the replayed state's \(some 0\)
free-other|free [^ ]* record [0-9]+: the allocator freed \[[0-9]+\], the replayed step \[[0-9]+\]
free-shared|free [^ ]* record [0-9]+: the rules reject CallCheck.Act.free
survivor-freed|known_survivor [^ ]* record [0-9]+: the allocator freed
known-survivor-count|known_survivor [^ ]* record [0-9]+: byte [0-9]+ is [0-9]+, the replayed state's
freed-listed|known_freed [^ ]* record [0-9]+: the snapshot has an untracked region
known-shared-freed|known_shared [^ ]* record [0-9]+: the allocator freed \[[0-9]+\], the replayed step \[\]
free-unlogged|a free outside a drop: op freed
free-used|free [^ ]* record [0-9]+: the rules reject CallCheck.Act.retain
write-into-shared|write_shared [^ ]* record [0-9]+: a store into [0-9]+, which is shared
ret-wrong|alloc [^ ]* record [0-9]+: the return of [0-9]+ does not hold exactly its reference
rc-byte|identity [^ ]* record [0-9]+: byte [0-9]+ is 4, the replayed state's \(some 3\)
entry-write|identity [^ ]* record [0-9]+: byte [0-9]+ is 110, the replayed state's \(some 111\)
alloc-hidden|alloc [^ ]* record [0-9]+: the snapshot has an untracked region
mem-omitted|alloc [^ ]* record [0-9]+: the snapshot omits the region
arg-missing|heap_capture_exclusive [^ ]* record [0-9]+: publish at [0-9]+: the rules reject
no-end|known_shared [^ ]*: the call did not end
hidden-free|identity [^ ]* record [0-9]+: the runtime's free 1000 inside the call
no-snaps|identity [^ ]* record [0-9]+: an operation without a snapshot before and after it
trailing|identity [^ ]* record [0-9]+: a return without a snapshot before it, or not the call's last record
unread|identity [^ ]* record [0-9]+: byte [0-9]+ of a tracked region not read
keep-write|identity [^ ]* record [0-9]+: byte [0-9]+ is [0-9]+, the replayed state's
count-low|identity [^ ]*: the count 1 at [0-9]+ is below the 2 references the entry assumes
store-entry|alloc [^ ]* record [0-9]+: a store into [0-9]+, which is shared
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
