# Relaxed-atomic reference counts in `lean.h`

Not planned to be proposed, because of its measured cost (PLAN.md,
*Concurrency, and the `m_rc` premise*); kept for reference.
Instead, `docs/TRUST.md` states as a premise that `lean.h`'s plain
accesses to `m_rc` behave as the relaxed atomics of this patch, and
`scripts/rc-codegen-check.sh` checks it against the patch below.

Everything below is against the pinned toolchain, v4.38.0-rc1
(`include/lean/lean.h`, lines 393-442 and 721-819, and Lean's sources at
the tag `v4.38.0-rc1`). The RC code of these ranges is unchanged from
v4.37.0, only moved; what v4.38.0-rc1 adds that matters here is the
exclusivity-check hoisting in `ByteArray` updates (see *Codegen
comparison*), which this patch defeats.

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
*Concurrency, and the `m_rc` premise*) through `lean.h`'s own RC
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

After the patch, every access to `m_rc` that `lean.h` executes is
atomic, header initialisation (`lean_set_st_header`,
`lean_set_non_heap_header`) included, which goes through
`lean_internal_set_rc`. There is one exception, and it is not a race. It
is new in
v4.38.0-rc1: `lean_sarray_ensure_exclusive` (lean.h:1297) ends with
`LEAN_ASSUME(r->m_rc == 1)` on the copy `lean_copy_sarray_nonlinear` has
just returned. Under Clang `__builtin_assume` does not evaluate its
argument; under GCC `LEAN_ASSUME` is `if (!(x)) __builtin_unreachable()`,
a plain read. Either way `r` is a fresh object no other thread can
reach yet, so a plain read of it is ordered before any other thread's
access and is not a data race. The patch leaves it alone: as an atomic
load it would be a side effect, which `__builtin_assume` ignores (with
a `-Wassume` warning). With the patch the assumption no longer has an
effect anyway (see *Codegen comparison*).

In `src/runtime` at v4.38.0-rc1:

- `object.cpp` accesses `m_rc` only through these helpers and
  `lean_get_rc_mt_addr`. The one exception is the deletion worklist
  (`set_next`/`get_next`, `memcpy` over the header), which only touches
  dead objects owned by the freeing thread. Its helper calls change with
  the patch: `dec` (object.cpp:340, the child decrement of
  `lean_del_core`), `lean_dec_ref_cold`, `lean_inc_ref_huge_n`,
  `is_unshared`, `lean_mark_mt` and `lean_mark_persistent` all read the
  count through `lean_internal_get_rc`, so the runtime has to be rebuilt
  with the patched header. `dec` reads the count twice, as
  `lean_dec_ref` did, and on a multi-threaded child a third time in
  `lean_is_never_freed`. Today the compiler can merge these plain reads;
  with the patch, in a release (non-TSan, `NDEBUG`) build,
  they are three relaxed loads before the RMW (four with asserts on,
  where `lean_is_never_freed` also asserts `!lean_is_st(o)`), unless
  `dec` gets the same read-once rewrite, with the sticky test on the
  same value. The patch does not include that rewrite; the upstream PR
  should.
- `sharecommon.cpp` also goes through the helpers.
- `compact.cpp:259` (`object_compactor::copy_object`) copies an object
  into the compacted region with `memcpy(mem, o, sz)`, which reads the
  source object's `m_rc` non-atomically before `lean_set_non_heap_header`
  overwrites the copy's. That is a race if another thread holds `o` and
  adjusts its count at the same time. `CompactedRegion.save` takes a
  borrowed object graph, and the restriction on concurrent use in
  `src/Lean/CompactedRegion.lean` is about the `Compactor` handle, not
  about other holders of the objects, so another thread can adjust a
  count during the copy. The upstream PR should start the copy after
  the header.
- `object_compactor::alloc` (`compact.cpp:163-180`) also writes header
  bytes without the setters: it zeroes each allocation and, when the
  buffer grows, copies the objects already compacted, headers included.
  Those are the compactor's private buffer, not live objects, so they
  are not races.
- The runtime's atomic read-modify-writes (`fetch_add` in `dec` and
  `lean_dec_ref_cold`, `fetch_sub` in `lean_inc_ref_huge_n`, all
  through `lean_get_rc_mt_addr`) are already atomic and unchanged.
  Every other runtime write of `m_rc` is a plain store, which the
  patch makes atomic. Most already go through `lean_internal_set_rc`:
  fresh objects through `lean_set_st_header` or
  `lean_set_non_heap_header` (`io.cpp`, `sharecommon.cpp`,
  `compact.cpp`) or `lean_set_task_header` (`object.cpp:1229`), and
  existing objects in `lean_inc_ref_huge_n`, `lean_mark_mt`,
  `lean_mark_persistent` and `sharecommon.cpp`'s `inc_st` (lines
  304-316). The single-threaded path of the child `dec` calls
  `lean_internal_sub_rc`, which writes `m_rc` directly today and
  through `lean_internal_set_rc` after the patch.

## The patch

Against v4.38.0-rc1's `src/include/lean/lean.h` (generated with
`diff -u` of the toolchain's `include/lean/lean.h` and an edited copy).
The hunks are the v4.37.0 draft's, at the new line numbers; `patch`
applies the v4.37.0 version with offsets and no fuzz.
The patch leaves the multi-threaded read-modify-writes and their
orderings alone (the relaxed `fetch_sub` of `lean_inc_ref_n`, the
`acq_rel` `fetch_add` of `lean_dec_ref_cold`). On a multi-threaded
object the only change is the load that picks the path.

```diff
--- a/src/include/lean/lean.h
+++ b/src/include/lean/lean.h
@@ -397,8 +397,10 @@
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
 
@@ -409,8 +411,10 @@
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
 
@@ -426,7 +430,9 @@
     // deterministically into the negative "sticky" range instead of being undefined behavior.
     // The wrapped value is detected and frozen in `lean_inc_ref_n`, which keeps `add` small enough
     // for the wrap to land inside the sticky range (see `LEAN_RC_INC_MAX`).
-    o->m_rc = (int)((unsigned)o->m_rc + (unsigned)add);
+    // Only the owning thread writes a single-threaded count, so this is a relaxed load and a relaxed
+    // store, not an atomic read-modify-write (which would be a locked instruction on x86-64).
+    lean_internal_set_rc(o, (int)((unsigned)lean_internal_get_rc(o) + (unsigned)add));
 #endif
 }
 
@@ -438,7 +444,8 @@
     atomic_fetch_sub_explicit((_Atomic(int)*)(&(o)->m_rc), sub, memory_order_seq_cst);
 #endif
 #else
-    o->m_rc -= sub;
+    // As in `lean_internal_add_rc`: only the owning thread writes a single-threaded count.
+    lean_internal_set_rc(o, lean_internal_get_rc(o) - sub);
 #endif
 }
 
@@ -728,9 +735,13 @@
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
@@ -747,9 +758,11 @@
 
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
@@ -788,11 +801,8 @@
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
@@ -811,11 +821,8 @@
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
as C++11 and C++20, and with `-fsanitize=thread` in C and C++ (checked
with the host's GCC 11.5 and clang 15.0.7).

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
void f_dec_known(lean_object *o) { lean_dec_ref_known(o, 2); }
```

and `loop.c`, the loop shape that v4.38.0-rc1's comments on
`LEAN_ASSUME` and `lean_unaligned_uint64` (lean.h:1301 and 1385-1390) are
written for:

```c
#include <lean/lean.h>
lean_object *f_fill64(lean_object *a, size_t n, uint64_t v) {
  for (size_t i = 0; i < n; i++) a = lean_byte_array_uset_uint64_le(a, 8*i, v + i);
  return a;
}
lean_object *f_fill8(lean_object *a, size_t n) {
  for (size_t i = 0; i < n; i++) a = lean_byte_array_uset(a, i, (uint8_t)i);
  return a;
}
```

This uses the toolchain's own clang (23.1.3, the compiler `leanc` uses)
and its bundled compiler headers. In C mode `lean.h` needs no libc
headers. `orig/lean` holds a copy of the toolchain's `include/lean`, and
`patched/lean` holds the same copy with the patch applied. `-DNDEBUG`
is how Lake's release builds and Lean's own build compile C. Without it
the asserts stay (calls to `lean_notify_assert`, whose line numbers
differ between the headers), and they change the baseline of the loop
comparison: with asserts on, the original `f_fill64` already checks
the count in every iteration, so the hoisting described below is a
property of assertion-disabled builds.

```sh
T=~/.elan/toolchains/leanprover--lean4---v4.38.0-rc1
for tgt in x86_64-linux-gnu aarch64-linux-gnu; do
  for f in t loop; do
    for d in orig patched; do
      $T/bin/clang --target=$tgt -O3 -DNDEBUG -S -nostdinc -isystem $T/include/clang \
        -I $d $f.c -o $d.$f.$tgt.s
    done
    diff orig.$f.$tgt.s patched.$f.$tgt.s   # after stripping directives and comments
  done
done
```

The same comparison was repeated with the host's clang 15.0.7 and GCC
11.5 (x86-64, C). Both showed the same pattern for `t.c`: identical,
except for the extra `mov` in `lean_is_exclusive` and `lean_is_shared`
and the reload in `lean_dec_ref_known`. GCC also lays
`lean_dec_ref_known` out differently with the patch (it drops the
original's sign test before the comparison with 1 and reorders the
child-decrement branches). For `loop.c`,
see the last item below.

**AArch64: identical for the first six functions.** For example,
`lean_dec_ref`:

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
decodes to a load and a compare, so the cost is a few bytes of code.

**Both targets: a reload in `lean_dec_ref_known`.** It tests
`lean_is_exclusive(o)` and, when that fails, calls `lean_dec_ref(o)`.
The original's two plain reads merge into one; the patch's two relaxed
loads do not, so the shared path loads the count twice (on AArch64 an
extra `ldr`, on x86-64 a `movl`/`cmpl` pair where the original reused
the flags of the first compare). The patch could read the count once
here too, by testing `rc == 1` and then `rc > 1` on the same value; it
does not yet.

**Both targets: the exclusivity check is no longer hoisted out of
`ByteArray` update loops. This is a real cost.** v4.38.0-rc1 added
`LEAN_ASSUME(r->m_rc == 1)` to `lean_sarray_ensure_exclusive` and the
`lean_unaligned_uint64` store type to `lean_byte_array_uset_uint64_le`
so that, in a loop of updates, the compiler can check `m_rc` once and
run the rest of the loop without it. Nothing stops it reusing a plain
load: no store in the loop can change `m_rc`, and a concurrent store
would be a data race, which the compiler may assume away. A relaxed
atomic load gives no such licence: the compiler cannot infer Lean's
exclusive ownership of the array from it, so, as far as it knows,
another thread may store to the count between iterations. In every
probe here (clang 23, clang 15, GCC 11), the compiler kept a relaxed
load of the count in each iteration. That is what was observed in
these loops, not a general rule: clang 23 does fold repeated relaxed
loads of a local atomic that does not escape. So with the patch every
iteration loads and tests the count again. `f_fill64` on x86-64 with clang 23:

```
orig: one check, then a check-free loop      patched: a check in every iteration
  cmpl  $1, (%rax)                          .LBB0_3:
  je    .LBB0_3                               movl  (%rax), %ecx      # m_rc
  ...   # call lean_copy_sarray_nonlinear     cmpl  $1, %ecx
.LBB0_3:                                      je    .LBB0_4
  movq  %rdx, 24(%rax)                        ...   # call lean_copy_sarray_nonlinear
  ...                                       .LBB0_4:
.LBB0_5:                                      leaq  (%rbx,%r15), %rcx
  leaq  (%rdx,%rcx), %rdi                     movq  %rcx, 24(%rax,%r15,8)
  movq  %rdi, 32(%rax,%rcx,8)                 incq  %r15
  incq  %rcx                                  cmpq  %r15, %r14
  cmpq  %rcx, %rsi                            jne   .LBB0_3
  jne   .LBB0_5
```

AArch64 (clang 23) and clang 15 behave the same way on `f_fill64`.
GCC 11 goes further with the original header: it hoists the check and
vectorises the store loop with 128-bit SIMD (using SSE3 and SSE4.1
instructions, which the host GCC's default target allows); with the patch it emits the same
scalar loop with a check per iteration. The byte loop `f_fill8`
differs by compiler: clang 23 hoists the original's check there too,
but clang 15 and GCC 11 already check the count in every iteration
with the original header (a byte store may alias `m_rc`), so for them
the check stays where it was; the patch only splits its
`cmpl $1, (reg)` into a `movl` and a register compare. The regression is about the 64-bit
`usetUInt64LE` stores that `lean_unaligned_uint64` was introduced for. Clang 23 also vectorises the original's
loop in the compiled Lean `bytes` benchmark below (the timed path is
`l_fill64___redArg`, which clang inlines into the specialised `forIn`
loop of `main`), and cannot vectorise the patched one.
The Lean loops this matters for are digit loops of the new
Lean-implemented big numbers (`Init.Data.Nat.Big`) whose baseline
hoists the check, such as `BigNat.addLoop`, whose `BigNat.set` is
`usetUInt64LE`. Compiled against the original header, its loop body
has no load of `m_rc`; against the patched one it has a load, a compare
and a branch per digit (measured below). Not every digit loop hoists
it today: the toolchain's own `divNLoop`, for example, already checks
the quotient buffer's count inside its outer loop.

Ways to keep the hoisting: an unchecked `uset` variant that the digit
loops call after one exclusivity check before the loop (tried on the
benchmark copies, see *Keeping the check out of the loop* under
*Benchmarks*: it needs a new C primitive as well as the change to
`Init.Data.Nat.Big`); or the Lean compiler hoisting `lean_is_exclusive`
out of loops itself (not tried).
Making `lean_is_exclusive` a plain read again is not one of them: it is
called on multi-threaded objects, whose counts other threads update.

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

## Benchmarks

### What was run here, and what it does not cover

The benchmark the plan below describes (two full Lean builds, then
`stage2`, the test suite and the bench suite on each) was not run. It
needs the runtime and every Lean library rebuilt against each header,
and three timed `stage2` builds per tree at `-j$(nproc)`, which is not
something to do on a shared host. What was run instead takes the
generated C of Lean programs and the inline RC paths, and compiles them
against each header:

- **Lean programs.** Each program is compiled once to C by the pinned
  toolchain's `lean`, then compiled twice by the toolchain's clang 23
  with `leanc`'s flags plus `-O3 -DNDEBUG` (as
  `tests/compile_bench/run_bench.sh` does), once with `-I orig` and once
  with `-I patched`, and linked by `leanc` against the toolchain's
  unmodified libraries. So the inline RC code in the programs' own
  functions is patched, but the runtime (`lean_dec_ref_cold`,
  `lean_del_core` and its child `dec`, `lean_mark_mt`) and the
  precompiled `Init`/`Std` code they call (including `Nat` big-number
  arithmetic) are the original in both builds. The two binaries'
  objects differ in every program (from 261 to 4059 changed instruction
  lines), so the comparison is not vacuous.
  - Seven from `tests/compile_bench` at v4.38.0-rc1, with the arguments
    their `.init.sh` uses under `TEST_BENCH`: `binarytrees` (21; up to
    nine tasks, so some objects multi-threaded), `binarytrees.st` (21),
    `deriv` (10), `rbmap` (2000000), `qsort` (400), `const_fold` (23,
    `LEAN_STACK_SIZE_KB=4194304`) and `unionfind` (3000000).
  - Three written for this measurement (sources in the appendix):
    `bytes`, a proof-indexed `ByteArray.usetUInt64LE` fill loop over
    64 KiB, 400000 times; `bigadd`, a verbatim copy of
    `Init.Data.Nat.Big.Basic`'s `addTail`/`addLoop`/`addCore` adding two
    4096-digit numbers 200000 times, each sum's low 4096 digits
    (`BigNat.take`, in place) feeding the next; and
    `mtshare`, 8 dedicated tasks that each turn a 10000-element array of
    multi-threaded boxed values into a list and drop it (an atomic
    increment per element inline, an atomic decrement per element in
    the runtime's child `dec`, object.cpp:340-350, when `lean_del_core`
    frees the list), on one shared array (500 times each, contended) or on
    an array per task (2000 times each, uncontended).
- **Microbenchmark of the inline paths.** `rc_loop.c` (appendix) runs
  `lean_inc_ref(o); lean_dec_ref(o);` in a loop, with a compiler
  barrier after each call so that the original header's plain path
  cannot cancel the pair. A driver runs it on T threads: each on its
  own single-threaded object (`st`), its own multi-threaded object
  (`mt`, uncontended atomics), or one multi-threaded object shared by
  all (`shared`). Its loop compiles to **byte-identical objects** with
  the two headers, as the codegen comparison predicts, so its rows are a
  control: they show this host's noise, not the patch.

Every run alternates which build goes first; 7 runs of each benchmark
with each header. `bigadd`'s row is from a second set of 7 runs, after
fixing the benchmark: its first version read a checksum byte of each sum after
`BigNat.take`, which made `take` copy the result every iteration
(0.745 s against 0.876 s, +18%, in the first set). Wall time and
user+system CPU are for the whole
process (the micro rows report the driver's own elapsed time divided by the
number of inc+dec pairs each thread runs, so with T threads it is not
the inverse of aggregate throughput). The driver's clock starts when
it returns from the start barrier, after the workers are released, and
stops after joining them, so these rows are controls for comparing the
two builds, not exact per-pair costs.

**Hardware and conditions.** AMD EPYC 9R14 (Zen 4), 2 sockets of 96
cores, one thread per core, 2 NUMA nodes, 1 MiB L2 per core, a KVM guest
running Amazon Linux 2023 (kernel 6.12). The host was shared with other
jobs: the load average was 100-107 throughout (on 192 cores). Runs were
under `nice`, in a 32 GiB memory-capped scope, with
`LEAN_NUM_THREADS=8`, not pinned to cores. Differences of a few percent are
not resolved here: the byte-identical `micro-shared-16` row moved by
15%.

| Benchmark | Metric | original median [min, max] | patched median [min, max] | change |
|---|---|---|---|---|
| `binarytrees` 21 | wall s | 1.198 [1.047, 1.270] | 1.186 [0.946, 1.232] | -1.0% (not resolved) |
| `binarytrees` 21 | CPU s | 4.527 [4.306, 5.050] | 4.470 [4.037, 4.842] | -1.3% (not resolved) |
| `binarytrees.st` 21 | wall s | 3.904 [3.762, 4.180] | 3.904 [3.717, 4.148] | 0.0% |
| `deriv` 10 | wall s | 1.050 [0.878, 1.289] | 0.993 [0.859, 1.198] | -5.4% (not resolved) |
| `rbmap` 2000000 | wall s | 0.691 [0.655, 0.780] | 0.701 [0.676, 0.745] | +1.3% (not resolved) |
| `qsort` 400 | wall s | 1.721 [1.644, 1.787] | 1.716 [1.680, 1.794] | -0.3% (not resolved) |
| `const_fold` 23 | wall s | 1.751 [1.624, 2.027] | 1.724 [1.601, 2.202] | -1.6% (not resolved) |
| `unionfind` 3000000 | wall s | 1.730 [1.636, 2.167] | 1.739 [1.625, 1.936] | +0.6% (not resolved) |
| `bytes` 400000 | wall s | 0.463 [0.460, 0.537] | 1.308 [1.271, 1.430] | **+182%** |
| `bigadd` 200000 | wall s | 0.617 [0.616, 0.621] | 0.740 [0.739, 0.742] | **+20%** |
| `mtshare` shared, 8 tasks | wall s | 0.757 [0.525, 0.845] | 0.721 [0.651, 0.797] | -4.8% (not resolved) |
| `mtshare` shared, 8 tasks | CPU s | 5.578 [3.950, 6.586] | 5.525 [4.857, 6.101] | -0.9% (not resolved) |
| `mtshare` private, 8 tasks | wall s | 0.297 [0.253, 0.379] | 0.289 [0.267, 0.357] | -2.5% (not resolved) |
| `mtshare` private, 8 tasks | CPU s | 2.091 [1.872, 2.436] | 2.066 [1.870, 2.389] | -1.2% (not resolved) |
| micro `st`, 1 thread (control) | ns/pair | 0.558 [0.542, 0.580] | 0.559 [0.543, 0.628] | identical code |
| micro `mt`, 1 thread (control) | ns/pair | 4.278 [4.162, 4.960] | 4.378 [4.179, 4.784] | identical code |
| micro `mt`, 16 threads (control) | ns/pair | 4.468 [4.199, 5.275] | 4.533 [4.187, 5.161] | identical code |
| micro `shared`, 8 threads (control) | ns/pair | 85.7 [68.5, 122.8] | 89.9 [71.8, 121.9] | identical code |
| micro `shared`, 16 threads (control) | ns/pair | 204.1 [170.1, 226.8] | 235.8 [176.1, 263.9] | identical code |

For the single-threaded programs the table shows wall time only.
Their CPU medians are within about 2% of wall and move the same way
except `rbmap`, whose CPU median moved +3.4% against +1.3% by wall
(all from the same runs).

What the numbers show:

- On the seven standard programs, and on the multi-threaded RC traffic
  of `mtshare`, these runs did not resolve a difference. The programs' code
  does differ (for example `deriv` inlines `lean_dec_ref_known`, and
  the patched copies have extra loads and compares), so this is a
  measurement, not a consequence of the codegen probes. It is
  inconclusive rather than a bound: seven runs on a loaded host give
  medians, and paired differences within one benchmark ranged widely
  (`const_fold`'s per-run wall changes from -9% to +29%).
- `ByteArray` update loops are slower, because the exclusivity check
  is no longer hoisted. The `bytes` process is 2.8x slower (its
  original loop is also vectorised). The `bigadd` process, built around
  a copy of the big-number digit-addition loop (a loop that
  benefits from v4.38.0-rc1's hoisting), is 20% slower by median
  wall time. That is the whole program: each iteration also allocates
  and zeroes the result (`zeros`), shrinks it in place with
  `BigNat.take` (where `BigNat.add` normalises instead) and reads a
  checksum byte; the loop alone was not timed. The disassembly shows what changed in the loop: the
  original peels the first digit and runs the rest with no load of
  `m_rc`, and the patched loop loads, compares and branches on it for
  every digit.

What they do not show:

- Anything about the runtime or the libraries rebuilt with the patch:
  `lean_dec_ref_cold`, `lean_del_core` and `Init`'s big-number code
  were the toolchain's in both builds. In particular `Nat` arithmetic
  on big numbers in a real program calls `Init`'s precompiled digit
  loops. Rebuilt with the patch, the addition loop, and any other
  digit loop whose baseline hoists the check, would lose it as the
  `bigadd` copy does (a prediction from codegen); how
  much that costs real `Nat` arithmetic was not measured, and need not
  be `bigadd`'s 20%: `Nat` addition also normalises its result
  and dispatches between the small and big representations, and multiplication and division have their own loops.
- AArch64, or any compiler other than clang 23, except as codegen.
- Elaboration-heavy workloads (`stage2`, the test suite), which are
  what the full plan measures.
- Small effects: on this shared host a difference of a few percent,
  and for some benchmarks more, is not resolved.

### Keeping the check out of the loop: an unchecked store

This tries the first remedy in *Codegen comparison* on the two loops
that regressed. Nothing in the toolchain was changed. The change has
three parts (sources in the appendix):

- **`lean.h`.** A new `lean_byte_array_uset_uint64_le_unchecked`. It
  does the store of `lean_byte_array_uset_uint64_le` without calling
  `lean_sarray_ensure_exclusive`, and it asserts exclusivity in debug
  builds only. For the benchmark it was added to a third copy of the
  headers, `companion/lean`, which is `patched/lean` plus this function.
- **Two Lean externs.** `ByteArray.ensureExclusive` is bound to the
  existing `lean_sarray_ensure_exclusive`, and is logically the
  identity. `ByteArray.usetUInt64LEUnchecked` is bound to the new
  function, and is logically `usetUInt64LE`.
- **The loops.** In `bytes_c.lean`, `fill64` calls `ensureExclusive`
  once and then runs the loop with unchecked stores. In
  `bigadd_c.lean`, `addCore` passes the buffer from `zeros` through
  `ensureExclusive` once, and `addLoop` and `addTail` store digits
  with `setUnchecked` (`BigNat.set` with the unchecked store). The
  untimed `fillLoop` is unchanged.

So the remedy is not only "a change to `Init.Data.Nat.Big`": it also
needs a C primitive that does not check, in `lean.h` or in the runtime.
It also has a safety cost. The unchecked store is modelled in Lean as
the checked one, so its C code is correct only when the array it is
given is exclusive at that store, and neither Lean's type system nor its
compiler enforces that. The obligation moves from a runtime check to
whoever writes each loop. The buffer that `ensureExclusive` returns,
and each store's result after it, must have no other reference until
the last unchecked store. Other references to the value passed *into*
`ensureExclusive` are harmless, since they make it copy (or, for an
array marked with `ByteArray.markLinear` while `LEAN_ABORT_ON_NONLINEAR`
is set, abort, as the checked store would). The hazards are
sharing the checked buffer before a store (keeping an intermediate
value alive past the next store, storing it in another object, passing
it to a function that keeps it) and calling an unchecked store on an
array whose exclusivity nothing established. Either way the store
silently mutates a shared value, and nothing reports it outside debug
builds. The compiler can create such sharing too: without
`@[never_extract]`, Lean's closed-term extraction could lift an
`ensureExclusive` of a constant buffer into a cached, persistent
constant, which every later call would then share (`ByteArray.markLinear`,
which also returns its argument with a guarantee about its RC, is
`@[never_extract]`). Both externs here carry it
(added after the timings; the generated C of all three programs is
byte-identical with and without it).
Keeping such a primitive internal to `Init` limits who can call it, but
each call still needs an audit. A verified FFI contract for it would
need exclusivity as a precondition.

One more difference from the original: the `fill64` and `f_fill64`
written here call `ensureExclusive` even when the loop stores nothing
(`i >= n`, `n == 0`), so a shared array is copied (or, if marked
linear, may abort) for nothing. A real
version should check only when it stores, as `bytes_c1` below does.
The measured fills always store.

**Codegen.** The same flags as before (`-O3 -DNDEBUG`; the Lean
programs with `leanc`'s flags), against `companion/lean`:

| Loop | Compiler | original | patched | patched + unchecked store |
|---|---|---|---|---|
| `loop.c`'s `f_fill64` (rewritten as below) | clang 23 x86-64 and AArch64, clang 15, GCC 11 | one check, then no `m_rc` load (see above) | a load of `m_rc` per iteration | one check, then a vectorised loop with no `m_rc` load, on all four |
| `bytes`, the timed fill loop (inlined into `main`'s loop) | clang 23 | one check, vectorised, first word peeled | load and branch per word, scalar | one check, vectorised, no peel |
| same | GCC 11 | one check, then vectorised (with scalar first and last words when the input was already exclusive; the copy path differs) | load and branch per word, scalar | one check, vectorised |
| `bigadd`, `addLoop`/`addTail` | clang 23 | no `m_rc` load in the digit loop; the result buffer is checked in `zeros`'s shrink, at the peeled first digit, and again before the final carry | load, compare and branch per digit | no check in the digit loops (which clang inlines into `addCore` and unrolls); the result buffer is checked before them, in `zeros`'s in-place shrink and in `ensureExclusive` |
| same | GCC 11 | no per-digit reload of `m_rc` (the digit loop tests a register, or nothing); the result buffer is checked in `zeros`'s shrink, loaded once more before the first digit, and reloaded in `addTail` before the final carry | reloaded per digit | no check in the digit loops; the same two checks before them |

The rewritten probe is:

```c
lean_object *f_fill64(lean_object *a, size_t n, uint64_t v) {
  a = lean_sarray_ensure_exclusive(a);
  for (size_t i = 0; i < n; i++) a = lean_byte_array_uset_uint64_le_unchecked(a, 8*i, v + i);
  return a;
}
```

So under clang and GCC the check is outside the loop again. That
follows from the construction, since the loop no longer contains a
check to hoist, and the assembly confirms it. The loops were found with
a script that lists each innermost backward-branch range and flags
zero-displacement loads, and were then read by hand.

**Timings.** The harness is the one above, with a third build: each
companion program is compiled once to C, then by clang 23 against
`companion/lean`. There were 7 runs, and the order of the three builds
cycled through all six permutations. The conditions were the same:
`nice`, a 32 GiB memory cap, `LEAN_NUM_THREADS=8`, no pinning. The
original and patched binaries are the ones from the table above,
re-timed in the same runs. The host was busier than for that table
(load average 156-184 on 192 cores, against 100-107), so compare
within this table only.

| Benchmark | Metric | original median [min, max] | patched | patched + unchecked store |
|---|---|---|---|---|
| `bytes` 400000 | wall s | 0.570 [0.508, 0.608] | 1.513 [1.457, 1.651], +166% | 0.634 [0.577, 0.677], +11% |
| `bigadd` 200000 | wall s | 0.792 [0.704, 0.813] | 0.907 [0.845, 0.973], +14.5% | 0.748 [0.676, 0.775], -5.5% |

The CPU medians are within 1% of wall and move the same way. All three
builds printed the same result in every run.

- **`bigadd`.** The unchecked store recovers the regression, and more:
  it was faster than the original in 6 of 7 paired runs (ratio 0.93 to
  1.01). Its code is not the original's: clang inlines the digit loops
  into `addCore` and unrolls them, with no check in them, while the
  original peels the first digit to check there. Why it is faster was
  not investigated further. The patched build's cost here
  was +14.5%, against +20% in the earlier set of runs on a quieter
  host. Seven runs do not pin it down more closely than that.
- **`bytes`.** The unchecked store recovers most of the 2.7x seen in these runs. It was
  still 8-16% slower than the original in every paired run. The two
  vector loops use the same vector store instructions. One thing that
  differs is where they start. The original peels the first word, so
  its 16-byte stores begin at data offset 8, 32 bytes into the object.
  The unchecked version starts at word 0, 24 bytes into the object, so
  presumably every vector store is misaligned. To test that, a variant
  (`bytes_c1`) stores word 0 before the loop, so the vector loop starts
  at word 1. In 7 more runs of the same kind, with only `bytes` at
  original, unchecked and the variant, the variant took 0.517 s
  [0.505, 0.562] against the original's 0.535 [0.509, 0.548] (-3.4%),
  while the plain unchecked version took 0.601 [0.564, 0.631] (+12.3%).
  That supports alignment as the explanation but does not isolate it:
  the variant's loop also differs in other ways (like the original's, it
  has a conditional exit between pairs of vector stores, and it has a
  short scalar tail).

What this shows: on these two loops, under the patched header, one
check before the loop plus unchecked stores gets back what the original
header's hoisting gave: inner loops with no load of `m_rc`, vectorised
for `bytes`, under clang 23 and GCC 11. The code is not identical to
the original's. In time, `bigadd` recovered fully (5.5% faster than the
original). `bytes` recovered most of the 2.7x but stayed 11% slower,
and only the variant that also stores the first word before the loop
matched the original.

What it does not show:

- Anything about `Init`'s real digit loops. These are copies of the
  addition loop; multiplication and division, and the toolchain rebuilt
  with the change, were not tried.
- A fix for loops that nobody rewrites. The remedy works per loop. A
  user's `ByteArray` loop like `bytes`, written with `set` or
  `usetUInt64LE`, keeps the patched header's cost unless it too uses an
  unchecked primitive, which ordinary user code should not (see the
  safety cost above). The same holds for `FloatArray` and the other
  scalar arrays.
- Whether the safety cost is acceptable. That is a design question, not
  a measurement.

### Full benchmark plan (not run)

For a human on a quiet machine. Use the same commit with and without
the patch, and the same compiler and flags. The test and bench targets
are the ones `tests/README.md` documents at v4.38.0-rc1.

```sh
git clone https://github.com/leanprover/lean4 && cd lean4 && git checkout v4.38.0-rc1
git worktree add ../lean4-relaxed v4.38.0-rc1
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
1 and 3 once the PR is open. Add a big-number benchmark (for example
`Nat` multiplication and addition of numbers of a few thousand digits)
to whatever is run: it is where the measurements above predict a cost.

| Measurement | v4.38.0-rc1 | patched | change |
|---|---|---|---|
| `stage2` build, wall (median of 3) | not run | not run | |
| `stage2` build, user CPU (median of 3) | not run | not run | |
| `make test`, wall | not run | not run | |
| `make bench`, per-benchmark (`measurements.jsonl`) | not run | not run | |
| `libleanshared.so` text size | not run | not run | |

Expectation: the measurements above found a cost in loops of
scalar-array updates whose exclusivity check the original header lets
the compiler hoist: the `bigadd` program, built around a copy of the
big-number digit-addition loop, was 20% slower as a whole, and the
vectorisable `bytes` loop 2.8x. The same codegen change shows up in
other such loops (for example a `lean_float_array_uset` loop with clang 23), whose
cost was not measured.
Elsewhere these runs resolved no difference, which is not the same as
showing there is none; the full plan is what would settle it.
The draft should not go upstream claiming "no measurable cost"
unless those loops are changed to keep the check out of the loop
(see *Codegen comparison* and *Keeping the check out of the loop*).

## Appendix: benchmark sources

`bytes.lean`:

```lean
/-! Fills a `ByteArray` in place with `usetUInt64LE` in a `USize`-indexed loop whose bounds come from
proofs, the shape of `Init.Data.Nat.Big`'s limb loops (`BigNat.set`), and whose exclusivity check
v4.38.0-rc1's `lean.h` lets the C compiler hoist (`LEAN_ASSUME` in `lean_sarray_ensure_exclusive`,
`lean_unaligned_uint64`). -/

theorem size_uset64 (b : ByteArray) (i : USize) (v : UInt64) (h) :
    (b.usetUInt64LE i v h).size = b.size := by
  simp [ByteArray.usetUInt64LE]

theorem ok {a : ByteArray} {n i : USize} (hn : n.toNat * 8 ≤ a.size) (hn2 : n.toNat * 8 < USize.size)
    (hi : i < n) : (8 * i).toNat + 8 ≤ a.size := by
  have hi' : i.toNat < n.toNat := hi
  have h8 : (8 : USize).toNat = 8 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have hs : USize.size = 2 ^ System.Platform.numBits := USize.size_eq_two_pow
  rw [USize.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]; omega

partial def fill64 (a : ByteArray) (n : USize) (hn : n.toNat * 8 ≤ a.size)
    (hn2 : n.toNat * 8 < USize.size) (i : USize) (v : UInt64) : ByteArray :=
  if hi : i < n then
    fill64 (a.usetUInt64LE (8 * i) (v + i.toUInt64) (ok hn hn2 hi)) n
      (by rw [size_uset64]; exact hn) hn2 (i + 1) v
  else a

def words : Nat := 1 <<< 13            -- 64 KiB: fits in L2, so the loop, not memory, is measured

def main (xs : List String) : IO Unit := do
  let reps := xs.head!.toNat!
  let mut a := ByteArray.mk (Array.replicate (8 * words) 0)
  let mut acc : UInt64 := 0
  for r in [0:reps] do
    let n := words.toUSize
    if h : n.toNat * 8 ≤ a.size ∧ n.toNat * 8 < USize.size then
      a := fill64 a n h.1 h.2 0 r.toUInt64
    acc := acc + a[0]!.toUInt64 + a[8 * words - 1]!.toUInt64
  IO.println acc
```

`bigadd.lean`:

```lean
/-! The limb-addition loop of v4.38.0-rc1's `Init.Data.Nat.Big.Basic` (`addTail`, `addLoop`,
`addCore`, copied verbatim apart from the namespace), compiled here so that its inlined
`BigNat.set` (`lean_byte_array_uset_uint64_le`) is built against the header under test.
`Nat` addition on big numbers calls the copy precompiled into the toolchain's `libInit`, which this
benchmark does not use. -/
open Lean.Runtime.Big Lean.Runtime.Big.BigNat

namespace Bench

def addTail (a : BigNat) (la i : USize) (hla : la.toNat = a.n) (k : UInt64) (c : BigNat)
    (hc : a.n < c.n) (hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := addc (a.get i (by omega)) 0 k
    addTail a la (i+1) hla p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c.set i (by have := not_lt_toNat h; omega) k
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

def addLoop (a b : BigNat) (la lb i : USize) (hla : la.toNat = a.n) (hlb : lb.toNat = b.n)
    (hab : b.n ≤ a.n) (k : UInt64) (c : BigNat) (hc : a.n < c.n) (hi : i.toNat ≤ lb.toNat) : BigNat :=
  if h : i < lb then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := addc (a.get i (by omega)) (b.get i (by omega)) k
    addLoop a b la lb (i+1) hla hlb hab p.2 (c.set i (by omega) p.1)
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else addTail a la i hla k c hc (by have := not_lt_toNat h; omega)
termination_by lb.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

def addCore (a b : BigNat) (hab : b.n ≤ a.n) (h : (a.n + 1) * 8 ≤ maxBytes) : BigNat :=
  addLoop a b a.usize b.usize 0 (usize_toNat a) (usize_toNat b) hab 0
    (zeros (a.usize + 1) (by rw [usize_succ_toNat]; exact h))
    (by rw [n_zeros, usize_succ_toNat]; omega) (by simp)

/-- Digits `seed * (i + 1)`, written with the same `set`. -/
partial def fillLoop (a : BigNat) (i : USize) (seed : UInt64) : BigNat :=
  if h : i.toNat < a.n then fillLoop (a.set i h (seed * (i.toUInt64 + 1))) (i + 1) seed else a

end Bench

def digits : Nat := 4096   -- 32 KiB per operand

/-- `reps` additions, each feeding the next (its low `k` digits), so none can be hoisted. -/
partial def go (a b : BigNat) (k : USize) (reps : Nat) (acc : UInt64) : UInt64 :=
  if reps = 0 then acc else
  if hab : b.n ≤ a.n then
    if h2 : (a.n + 1) * 8 ≤ maxBytes then
      let c := Bench.addCore a b hab h2
      -- Read the checksum byte first, so that `c` is exclusive again by the time `take` shrinks it
      -- in place (reading it afterwards would make `take` copy the 32 KiB result).
      let acc := acc + c.bytes[8 * (reps % digits)]!.toUInt64
      if hk : k.toNat ≤ c.n then go (c.take k hk) b k (reps - 1) acc
      else acc
    else acc
  else acc

def main (xs : List String) : IO Unit := do
  let reps := xs.head!.toNat!
  let k := digits.toUSize
  if h : k.toNat * 8 ≤ maxBytes then
    let a := Bench.fillLoop (zeros k h) 0 0x9e3779b97f4a7c15
    let b := Bench.fillLoop (zeros k h) 0 0xc2b2ae3d27d4eb4f
    IO.println (go a b k reps 0)
```

`mtshare.lean`:

```lean
/-! Multi-threaded RC traffic: `T` tasks share one array of boxed values, so the array and its
elements are marked multi-threaded when the closures are spawned. Each task repeatedly copies
the elements into a fresh list (an atomic increment per element) and drops it (an atomic
decrement per element in the runtime's child `dec`, once `lean_dec_ref_cold` starts freeing the
list). With `shared = false` each task gets its own
array, also multi-threaded, so the atomics are uncontended. -/

structure Box where
  val : Nat
  tag : String

def collect (a : Array Box) : List Box := a.foldr (· :: ·) []

partial def work (a : Array Box) (reps : Nat) (acc : Nat) : Nat :=
  if reps = 0 then acc
  else
    let l := collect a
    work a (reps - 1) (acc + (l.headD ⟨0, ""⟩).val + l.length)

def mkArr (k n : Nat) : Array Box := (Array.range n).map fun i => ⟨i + k, toString i⟩

def main (xs : List String) : IO Unit := do
  let [t, n, reps, mode] := xs | throw (.userError "usage: T N REPS shared|private")
  let (t, n, reps) := (t.toNat!, n.toNat!, reps.toNat!)
  let shared := mkArr 0 n
  let tasks := (List.range t).map fun k =>
    let a := if mode == "shared" then shared else mkArr (k + 1) n
    Task.spawn (prio := .dedicated) fun _ => work a reps 0
  IO.println (tasks.foldl (fun acc tk => acc + tk.get) 0)
```

`rc_loop.c`, compiled with the toolchain's clang as above; the driver
(`rc_micro.c`, host GCC, `-O2 -fPIC`, linked by `leanc`) only starts the
threads, times them with `CLOCK_MONOTONIC` and checks the final
counts:

```c
/* The timed loop, in its own translation unit so that it includes only lean.h and is compiled by
   the toolchain's clang exactly as leanc compiles generated code. A compiler barrier after each call
   stops the compiler from cancelling the increment against the decrement (it could on the original
   header's plain single-threaded path, not on the patched header's atomic accesses). */
#include <lean/lean.h>
#define BAR() __asm__ __volatile__("" ::: "memory")
void rc_loop(lean_object *o, long iters) {
  for (long i = 0; i < iters; i++) {
    lean_inc_ref(o); BAR();
    lean_dec_ref(o); BAR();
  }
}
```

The unchecked store, added after `lean_byte_array_uset_uint64_le` in the
`companion/lean/lean.h` copy:

```c
/* `lean_byte_array_uset_uint64_le` without the exclusivity check. The caller must own `a`
   exclusively (`lean_is_exclusive(a)`), for example because it called
   `lean_sarray_ensure_exclusive` on it before a loop whose only use of the array is a chain of
   these stores. Nothing checks this outside debug builds: if `a` is shared, the store is visible
   through every other reference. */
static inline lean_obj_res lean_byte_array_uset_uint64_le_unchecked(lean_obj_arg a, size_t i, uint64_t v) {
    assert(lean_is_exclusive(a));
    assert(i + 8 <= lean_sarray_size(a));
    uint8_t * p = lean_sarray_cptr(a) + i;
#if defined(__GNUC__) || defined(__clang__)
    ((lean_unaligned_uint64 *)p)->m_val = v;
#else
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
    p[4] = (uint8_t)(v >> 32);
    p[5] = (uint8_t)(v >> 40);
    p[6] = (uint8_t)(v >> 48);
    p[7] = (uint8_t)(v >> 56);
#endif
    return a;
}
```

`bytes_c.lean`:

```lean
/-! `bytes.lean` with an unchecked store: one exclusivity check before the loop
(`ByteArray.ensureExclusive`, `lean_sarray_ensure_exclusive`), then stores that do not check
(`ByteArray.usetUInt64LEUnchecked`, `lean_byte_array_uset_uint64_le_unchecked`). -/

/-- Returns `a`, copied if it is shared, so that the result is exclusive. -/
@[never_extract, extern "lean_sarray_ensure_exclusive"]
def ByteArray.ensureExclusive (a : ByteArray) : ByteArray := a

/-- `usetUInt64LE` without the exclusivity check. Callers must own `a` exclusively. -/
@[never_extract, extern "lean_byte_array_uset_uint64_le_unchecked"]
def ByteArray.usetUInt64LEUnchecked (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) : ByteArray :=
  a.usetUInt64LE i v h

theorem size_uset64u (b : ByteArray) (i : USize) (v : UInt64) (h) :
    (b.usetUInt64LEUnchecked i v h).size = b.size := by
  simp [ByteArray.usetUInt64LEUnchecked, ByteArray.usetUInt64LE]

theorem ok {a : ByteArray} {n i : USize} (hn : n.toNat * 8 ≤ a.size) (hn2 : n.toNat * 8 < USize.size)
    (hi : i < n) : (8 * i).toNat + 8 ≤ a.size := by
  have hi' : i.toNat < n.toNat := hi
  have h8 : (8 : USize).toNat = 8 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have hs : USize.size = 2 ^ System.Platform.numBits := USize.size_eq_two_pow
  rw [USize.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]; omega

/-- The loop: `a` must be exclusive on entry. -/
partial def fill64u (a : ByteArray) (n : USize) (hn : n.toNat * 8 ≤ a.size)
    (hn2 : n.toNat * 8 < USize.size) (i : USize) (v : UInt64) : ByteArray :=
  if hi : i < n then
    fill64u (a.usetUInt64LEUnchecked (8 * i) (v + i.toUInt64) (ok hn hn2 hi)) n
      (by rw [size_uset64u]; exact hn) hn2 (i + 1) v
  else a

@[inline] def fill64 (a : ByteArray) (n : USize) (hn : n.toNat * 8 ≤ a.size)
    (hn2 : n.toNat * 8 < USize.size) (i : USize) (v : UInt64) : ByteArray :=
  fill64u a.ensureExclusive n hn hn2 i v

def words : Nat := 1 <<< 13            -- 64 KiB: fits in L2, so the loop, not memory, is measured

def main (xs : List String) : IO Unit := do
  let reps := xs.head!.toNat!
  let mut a := ByteArray.mk (Array.replicate (8 * words) 0)
  let mut acc : UInt64 := 0
  for r in [0:reps] do
    let n := words.toUSize
    if h : n.toNat * 8 ≤ a.size ∧ n.toNat * 8 < USize.size then
      a := fill64 a n h.1 h.2 0 r.toUInt64
    acc := acc + a[0]!.toUInt64 + a[8 * words - 1]!.toUInt64
  IO.println acc
```

`bytes_c1.lean`, the alignment variant, is `bytes_c.lean` with this `fill64`:

```lean
/-- As `fill64` in `bytes_c.lean`, but storing the first word before the loop, so that the loop's
stores start 8 bytes later (an alignment experiment). -/
@[inline] def fill64 (a : ByteArray) (n : USize) (hn : n.toNat * 8 ≤ a.size)
    (hn2 : n.toNat * 8 < USize.size) (i : USize) (v : UInt64) : ByteArray :=
  if hi : i < n then
    fill64u (a.ensureExclusive.usetUInt64LEUnchecked (8 * i) (v + i.toUInt64) (ok hn hn2 hi)) n
      (by rw [size_uset64u]; exact hn) hn2 (i + 1) v
  else a
```

`bigadd_c.lean` is `bigadd.lean` with a new module docstring, these definitions at the top of
`namespace Bench`:

```lean
/-- Returns `a`, copied if it is shared, so that the result is exclusive. -/
@[never_extract, extern "lean_sarray_ensure_exclusive"]
def _root_.ByteArray.ensureExclusive (a : ByteArray) : ByteArray := a

/-- `usetUInt64LE` without the exclusivity check. Callers must own `a` exclusively. -/
@[never_extract, extern "lean_byte_array_uset_uint64_le_unchecked"]
def _root_.ByteArray.usetUInt64LEUnchecked (a : ByteArray) (i : USize) (v : UInt64)
    (h : i.toNat + 8 ≤ a.size) : ByteArray :=
  a.usetUInt64LE i v h

theorem size_usetUInt64LEUnchecked (b : ByteArray) (i : USize) (v : UInt64) (h) :
    (b.usetUInt64LEUnchecked i v h).size = b.size := by
  simp [ByteArray.usetUInt64LEUnchecked, size_usetUInt64LE]

@[inline] def ensureExclusive (a : BigNat) : BigNat := ⟨a.bytes.ensureExclusive, a.size_mod, a.size_le⟩

@[simp] theorem n_ensureExclusive (a : BigNat) : (ensureExclusive a).n = a.n := rfl

/-- `BigNat.set` without the exclusivity check. Callers must own `a` exclusively. -/
@[inline] def setUnchecked (a : BigNat) (i : USize) (h : i.toNat < a.n) (v : UInt64) : BigNat where
  bytes := a.bytes.usetUInt64LEUnchecked (i <<< 3) v (offset_ok h)
  size_mod := by rw [size_usetUInt64LEUnchecked]; exact a.size_mod
  size_le := by rw [size_usetUInt64LEUnchecked]; exact a.size_le

@[simp] theorem n_setUnchecked (a : BigNat) (i : USize) (h : i.toNat < a.n) (v : UInt64) :
    (setUnchecked a i h v).n = a.n := by
  simp [setUnchecked, n, size_usetUInt64LEUnchecked]
```

and `addLoop`, `addTail` and `addCore` changed as follows (`diff bigadd.lean bigadd_c.lean`, the
docstring and the added definitions omitted):

```diff
-    addTail a la (i+1) hla p.2 (c.set i (by omega) p.1) (by simp; omega)
+    addTail a la (i+1) hla p.2 (setUnchecked c i (by omega) p.1) (by simp; omega)
-  else c.set i (by have := not_lt_toNat h; omega) k
+  else setUnchecked c i (by have := not_lt_toNat h; omega) k
-    addLoop a b la lb (i+1) hla hlb hab p.2 (c.set i (by omega) p.1)
+    addLoop a b la lb (i+1) hla hlb hab p.2 (setUnchecked c i (by omega) p.1)
-    (zeros (a.usize + 1) (by rw [usize_succ_toNat]; exact h))
-    (by rw [n_zeros, usize_succ_toNat]; omega) (by simp)
+    (ensureExclusive (zeros (a.usize + 1) (by rw [usize_succ_toNat]; exact h)))
+    (by rw [n_ensureExclusive, n_zeros, usize_succ_toNat]; omega) (by simp)
```
