# Relaxed-atomic reference counts in `lean.h`

Status: Draft. Kim opens it on leanprover/lean4 once milestone 3 has the
proof that motivates it.

Everything below is against the pinned toolchain, v4.37.0
(`include/lean/lean.h`, lines 380-433 and 714-805).

## Motivation

`m_rc` is a plain `int`. Outside TSan, `lean_internal_get_rc` reads it
with a plain load. `lean_dec_ref` and `lean_inc_ref_n` call it on every
object, then pick the atomic path when the count is negative
(multi-threaded). Meanwhile another thread holding a reference to the
same object can be running `atomic_fetch_add` (`lean_dec_ref_cold`) or
`atomic_fetch_sub` (`lean_inc_ref_n`) on that field. Under C11
(5.1.2.4p25) and C++ ([intro.races]), a non-atomic read and a
conflicting atomic write in different threads, with neither happening
before the other, is a data race, and the behaviour is undefined. The
code works in practice because x86-64 and AArch64 compilers emit a
plain move either way. That is a fact about the compiler, not about the
language.

lean-verified-c-compiler's concurrency theorem is stated for
data-race-free programs. A program containing this race has undefined
behaviour, so the theorem says nothing about it, and lean-c-ffi-proofs
cannot discharge its multi-threaded-object assumption (PLAN.md,
*Concurrency, and the upstream proposal*) through `lean.h`'s own RC
code. If every access to `m_rc` is atomic, even relaxed, the program
has no data races in the C11 sense (under the implementation assumption
about the atomic cast stated below), and the theorem applies.

## Design

- `lean_internal_get_rc` and `lean_internal_set_rc` become relaxed
  atomic loads and stores. They use the same cast,
  `(_Atomic(int)*)&o->m_rc`, that `lean_get_rc_mt_addr` and the TSan
  branch already use. In C++, `_Atomic(t)` is `std::atomic<t>` (lean.h:40),
  so the C++ branch calls `std::atomic_load_explicit` and
  `std::atomic_store_explicit`, as the TSan branch does.
- **Single-threaded counts change by a relaxed load and a relaxed store,
  not by an atomic read-modify-write.** A relaxed `atomic_fetch_add` is
  `lock incl`/`lock xadd` on x86-64, and on AArch64 it is a call to
  `__aarch64_ldadd4_relax` (outline atomics, the default) or an
  `ldxr`/`stxr` loop (see the codegen section). We don't need an RMW
  here. A positive count is written only by the thread that owns the
  object: an object is marked multi-threaded (`lean_mark_mt`, negative
  count) before another thread can reach it, and a count never goes
  from negative back to positive. Other threads never write a
  single-threaded count, so no update can be lost between the load and
  the store. Both accesses are atomic, so even a stray concurrent read
  would not be a data race.
- `lean_internal_add_rc` keeps its unsigned arithmetic. The relaxed load
  yields an `int`, which is converted to `unsigned`, added, and converted
  back to `int`. That is exactly today's computation, wrap into the
  sticky range included. The final conversion is implementation-defined
  in C11 (6.3.1.3p3) and modular on GCC and Clang, as it is today. The
  TSan branch, which does use `atomic_fetch_add`, is also well-defined
  on overflow: C11 7.17.7.5p3 says signed atomic arithmetic uses "two's
  complement representation with silent wrap-around on overflow; there
  are no undefined results", and C++20 [atomics.types.int] specifies
  fetch-add on a signed type as if it were computed in the corresponding
  unsigned type. The patch leaves the TSan branches alone.
- **Callers read the count once.** Compilers do not merge two relaxed
  atomic loads the way they merge two plain loads. If the callers were
  left as they are, `lean_inc_ref_n` (`lean_is_st`, then
  `lean_internal_add_rc`), `lean_dec_ref` (two `lean_internal_get_rc`
  calls, then `lean_internal_sub_rc`), `lean_is_exclusive` and
  `lean_is_shared` would each issue two or three loads of `m_rc` where
  they issue one today. Compiling a version of the patch that changed
  only the four helpers confirmed this: it added a load to each of these
  functions on both targets. So the patch has each of these
  functions read `rc` once, test that value, and write back with
  `lean_internal_set_rc`:
  - `lean_inc_ref_n` tests `rc > 0` (`lean_is_st`) and
    `(unsigned)rc > (unsigned)LEAN_RC_STICKY` (`lean_is_unstuck_mt`) on
    that value.
  - `lean_is_exclusive` becomes `rc == 1`, and `lean_is_shared` becomes
    `rc > 1`. Both values imply single-threaded, so the separate
    `lean_is_st` test was redundant.

  These rewrites are value-for-value: in each function the original's
  separate reads all see the owner's last write. The one exception is a
  multi-threaded count changing between `lean_dec_ref`'s two reads, and
  there neither value is 0 or above 1. `lean_internal_add_rc` and
  `lean_internal_sub_rc` stay, with relaxed load and store bodies,
  because the runtime calls them (`src/runtime/object.cpp`, for example
  `lean_dec_ref_cold`).
- Under TSan, the rewritten callers now update a single-threaded count
  with a seq_cst load and a seq_cst store instead of a seq_cst RMW. The
  result is the same, and TSan still sees no race.
- Not chosen: declaring `m_rc` as `_Atomic(int)`. That changes the type
  of a public struct field, one that FFI code and the runtime initialise
  directly. The cast is existing practice in `lean.h`, but ISO C11
  does not make it valid by itself. `_Atomic(int)` need not have the
  size, alignment or representation of `int` (6.2.5p27), and accessing an
  `int` object through an `_Atomic(int)` lvalue is outside the aliasing
  rules (6.5p7). In C++, casting `&o->m_rc` to `std::atomic<int>*` does
  not create a `std::atomic<int>` object. C++20 `std::atomic_ref<int>`
  would be the conforming spelling, but `lean.h` is also included by
  pre-C++20 FFI code. So data-race freedom holds under an implementation
  assumption, the same one the multi-threaded path relies on today: the
  compiler (GCC, Clang) gives `_Atomic(int)` the layout of `int` and
  treats atomic accesses through the cast pointer as atomic accesses to
  the object. lean-c-ffi-proofs' C proofs use the C11 header, and the C
  semantics they are proved in must support that assumption.

After the patch, every access to `m_rc` in `lean.h` is atomic. That
includes header initialisation (`lean_set_st_header`,
`lean_set_non_heap_header`), which goes through `lean_internal_set_rc`.
v4.37.0's `src/runtime/object.cpp` accesses `m_rc` only through these
helpers and `lean_get_rc_mt_addr`. The one exception is the deletion
worklist (`set_next`/`get_next`, `memcpy` over the header), which only
touches dead objects owned by the freeing thread. The upstream PR should
re-check the rest of `src/runtime`.

## The patch

Against v4.37.0's `src/include/lean/lean.h` (generated with `diff -u` of
the toolchain's `include/lean/lean.h` and an edited copy).

```diff
--- a/src/include/lean/lean.h
+++ b/src/include/lean/lean.h
@@ -388,8 +388,10 @@
 #else
     return atomic_load_explicit((_Atomic(int)*)(&(o)->m_rc), memory_order_seq_cst);
 #endif
+#elif defined(__cplusplus)
+    return std::atomic_load_explicit((_Atomic(int)*)(&(o)->m_rc), std::memory_order_relaxed);
 #else
-    return o->m_rc;
+    return atomic_load_explicit((_Atomic(int)*)(&(o)->m_rc), memory_order_relaxed);
 #endif
 }
 
@@ -400,8 +402,10 @@
 #else
     atomic_store_explicit((_Atomic(int)*)(&(o)->m_rc), rc, memory_order_seq_cst);
 #endif
+#elif defined(__cplusplus)
+    std::atomic_store_explicit((_Atomic(int)*)(&(o)->m_rc), rc, std::memory_order_relaxed);
 #else
-    o->m_rc = rc;
+    atomic_store_explicit((_Atomic(int)*)(&(o)->m_rc), rc, memory_order_relaxed);
 #endif
 }
 
@@ -417,7 +421,9 @@
     // deterministically into the negative "sticky" range instead of being undefined behavior.
     // The wrapped value is detected and frozen in `lean_inc_ref_n`, which keeps `add` small enough
     // for the wrap to land inside the sticky range (see `LEAN_RC_INC_MAX`).
-    o->m_rc = (int)((unsigned)o->m_rc + (unsigned)add);
+    // Only the owning thread writes a single-threaded count, so this is a relaxed load and a relaxed
+    // store, not an atomic read-modify-write (which would be a locked instruction on x86-64).
+    lean_internal_set_rc(o, (int)((unsigned)lean_internal_get_rc(o) + (unsigned)add));
 #endif
 }
 
@@ -429,7 +435,8 @@
     atomic_fetch_sub_explicit((_Atomic(int)*)(&(o)->m_rc), sub, memory_order_seq_cst);
 #endif
 #else
-    o->m_rc -= sub;
+    // As in `lean_internal_add_rc`: only the owning thread writes a single-threaded count.
+    lean_internal_set_rc(o, lean_internal_get_rc(o) - sub);
 #endif
 }
 
@@ -720,9 +727,13 @@
         lean_inc_ref_huge_n(o, n);
         return;
     }
-    if (LEAN_LIKELY(lean_is_st(o))) {
-        lean_internal_add_rc(o, n);
-    } else if (lean_is_unstuck_mt(o)) {
+    // Read the count once: the read is a relaxed atomic load, which the compiler does not merge
+    // with a second one. The tests below are `lean_is_st` and `lean_is_unstuck_mt` on that value,
+    // and the single-threaded update is `lean_internal_add_rc` without re-reading it.
+    int rc = lean_internal_get_rc(o);
+    if (LEAN_LIKELY(rc > 0)) {
+        lean_internal_set_rc(o, (int)((unsigned)rc + (unsigned)n));
+    } else if ((unsigned)rc > (unsigned)LEAN_RC_STICKY) {
 #ifdef __cplusplus
         std::atomic_fetch_sub_explicit(lean_get_rc_mt_addr(o), n, std::memory_order_relaxed);
 #else
@@ -739,9 +750,11 @@
 
 // sync with tests/verif/Verif/runtime/RC.lean (`decRef`)
 static inline LEAN_ALWAYS_INLINE void lean_dec_ref(lean_object * o) {
-    if (LEAN_LIKELY(lean_internal_get_rc(o) > 1)) {
-        lean_internal_sub_rc(o, 1);
-    } else if (lean_internal_get_rc(o) != 0) {
+    // Read the count once (see `lean_inc_ref_n`).
+    int rc = lean_internal_get_rc(o);
+    if (LEAN_LIKELY(rc > 1)) {
+        lean_internal_set_rc(o, rc - 1);
+    } else if (rc != 0) {
         lean_dec_ref_cold(o);
     }
 }
@@ -781,11 +794,8 @@
 static inline lean_external_object * lean_to_external(lean_object * o) { assert(lean_is_external(o)); return (lean_external_object*)(o); }
 
 static inline bool lean_is_exclusive(lean_object * o) {
-    if (LEAN_LIKELY(lean_is_st(o))) {
-        return lean_internal_get_rc(o) == 1;
-    } else {
-        return false;
-    }
+    // A count of 1 is single-threaded, so one read decides it.
+    return lean_internal_get_rc(o) == 1;
 }
 
 static inline uint8_t lean_is_exclusive_obj(lean_object * o) {
@@ -797,11 +807,8 @@
 }
 
 static inline bool lean_is_shared(lean_object * o) {
-    if (LEAN_LIKELY(lean_is_st(o))) {
-        return lean_internal_get_rc(o) > 1;
-    } else {
-        return false;
-    }
+    // A count above 1 is single-threaded, so one read decides it.
+    return lean_internal_get_rc(o) > 1;
 }
 
 static inline bool lean_is_marked_linear_core(b_lean_obj_arg o) {
```

The patched header compiles without warnings as C11 (`-Wall -Wextra`),
as C++11 and C++20, and with `-fsanitize=thread` in C and C++.

## Codegen comparison

Test file `t.c`:

```c
#include <lean/lean.h>
void f_inc(lean_object *o) { lean_inc_ref(o); }
void f_dec(lean_object *o) { lean_dec_ref(o); }
void f_inc_n(lean_object *o) { lean_inc_ref_n(o, 5); }
void f_inc_n_var(lean_object *o, size_t n) { lean_inc_ref_n(o, n); }
bool f_excl(lean_object *o) { return lean_is_exclusive(o); }
bool f_shared(lean_object *o) { return lean_is_shared(o); }
```

This uses the toolchain's own clang (23.1.3, the compiler `leanc` uses)
and its bundled compiler headers. In C mode `lean.h` needs no libc
headers. `orig/lean` holds a copy of the toolchain's `include/lean`, and
`patched/lean` holds the same copy with the patch applied:

```sh
T=~/.elan/toolchains/leanprover--lean4---v4.37.0
for tgt in x86_64-linux-gnu aarch64-linux-gnu; do
  for d in orig patched; do
    $T/bin/clang --target=$tgt -O3 -S -nostdinc -isystem $T/include/clang \
      -I $d t.c -o $d.$tgt.s
  done
  diff orig.$tgt.s patched.$tgt.s   # after stripping directives and comments
done
```

The same comparison was repeated with the host's clang 15.0.7 (x86-64,
C and `clang++ -std=c++20`) and GCC 11.5 (x86-64). Each compiler
showed the same pattern: identical, except for the extra `mov` in
`lean_is_exclusive` and `lean_is_shared`.

**AArch64: identical.** All six functions produce the same
instructions. For example, `lean_dec_ref`:

```
ldr  w8, [x0]
cmp  w8, #2
b.lt .LBB1_2
sub  w8, w8, #1
str  w8, [x0]
ret
.LBB1_2:
cbz  w8, .LBB1_4
b    lean_dec_ref_cold
```

**x86-64: identical for `lean_inc_ref`, `lean_inc_ref_n` (constant and
variable `n`) and `lean_dec_ref`.** For example, `lean_inc_ref`, before
and after:

```
movl  (%rdi), %eax
testl %eax, %eax
jle   .LBB0_2
incl  %eax
movl  %eax, (%rdi)
retq
.LBB0_2:
cmpl  $-1879048191, %eax   # 0x90000001: lean_is_unstuck_mt
jb    .LBB0_4
lock decl (%rdi)           # the existing multi-threaded path
```

**x86-64: one extra instruction in `lean_is_exclusive` and
`lean_is_shared`.** None of clang 23, clang 15 or GCC 11 folds an atomic
load into a `cmp` memory operand:

```
orig                      patched
cmpl  $1, (%rdi)          movl  (%rdi), %eax
sete  %al                 cmpl  $1, %eax
                          sete  %al
```

`lean_is_shared` is the same, with `$2` and `setge`. The work is
unchanged: one load, one compare. A `cmp` with a memory operand already
decodes to a load and a compare, so the cost should be a few bytes of
code and nothing measurable. The benchmark should confirm this.

**Why not an RMW for the single-threaded path.** Here the same relaxed
increment of an `int *` is written both ways, in a standalone file
`rmw.c` (`atomic_fetch_add_explicit(p, 1, memory_order_relaxed)` versus
`atomic_load_explicit` followed by `atomic_store_explicit`), compiled
with the same command:

```
                         atomic_fetch_add (relaxed)     load; add; store (relaxed)
x86-64                   lock incl (%rdi)               incl (%rdi)
AArch64 (default)        bl __aarch64_ldadd4_relax      ldr; add; str
AArch64 -mno-outline-    ldxr; add; stxr; cbnz loop     ldr; add; str
  atomics
```

## Benchmark plan

Not run here; the commands are for a human on a quiet machine. Use the
same commit with and without the patch, and the same compiler and flags.
The test and bench targets are the ones `tests/README.md` documents at
v4.37.0.

```sh
git clone https://github.com/leanprover/lean4 && cd lean4 && git checkout v4.37.0
git worktree add ../lean4-relaxed v4.37.0
git -C ../lean4-relaxed apply /path/to/relaxed-rc.patch
for tree in . ../lean4-relaxed; do
  (cd $tree && cmake --preset release && make -C build/release -j"$(nproc)" stage1)
done

# 1. stage2 build: the stage1 compiler, whose runtime and generated C are
#    built against each header, compiling Lean itself. Three runs each.
for tree in . ../lean4-relaxed; do
  for i in 1 2 3; do
    # also drop the ExternalProject stamps, or make skips the rebuild
    rm -rf $tree/build/release/stage2 $tree/build/release/stage2-prefix
    /usr/bin/time -v make -C $tree/build/release -j"$(nproc)" stage2 \
      2> $tree/stage2.$i.time
  done
done

# 2. Test suite wall time.
for tree in . ../lean4-relaxed; do
  CTEST_PARALLEL_LEVEL="$(nproc)" CTEST_OUTPUT_ON_FAILURE=1 \
    /usr/bin/time -v make -C $tree/build/release -j"$(nproc)" test 2> $tree/test.time
done

# 3. The bench suite (writes tests/measurements.jsonl in each tree).
for tree in . ../lean4-relaxed; do
  make -C $tree/build/release -j"$(nproc)" bench
done

# 4. Code size.
size build/release/stage1/lib/lean/libleanshared.so \
     ../lean4-relaxed/build/release/stage1/lib/lean/libleanshared.so
```

The maintainers' PR benchmark runner can replace the local runs of steps
1 and 3 once the PR is open.

| Measurement | v4.37.0 | patched | change |
|---|---|---|---|
| `stage2` build, wall (median of 3) | TODO | TODO | TODO |
| `stage2` build, user CPU (median of 3) | TODO | TODO | TODO |
| `make test`, wall | TODO | TODO | TODO |
| `make bench`, per-benchmark (`measurements.jsonl`) | TODO | TODO | TODO |
| `libleanshared.so` text size | TODO | TODO | TODO |

Expectation: no change on AArch64, where the code is identical. On x86-64
the only difference is in code that inlines `lean_is_exclusive` or
`lean_is_shared`, and it should be within noise.
