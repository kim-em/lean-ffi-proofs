/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The contract fixtures (PLAN.md, *Testing*): calls runtime functions and
prints what they did, for `contractcheck` to compare with the contracts
in `LeanObjectModel.Runtime` and the count primitives in `LeanObjectModel.RC`.

Output, one record per line, numbers in hex (counts as signed decimal):
  inc RC N RC'          lean_inc_ref_n(o, N) on a count RC
  dec RC RC'            lean_dec_ref(o) on a count RC it does not free
  cold RC RC'           lean_dec_ref_cold(o) called directly, likewise
  ctor TAG N SSZ HDR LAST REUSED   lean_alloc_ctor: the 8 header bytes,
        the last word of the block (when padded, else -), and whether the
        block is one just freed after being filled with 0xff (1), so that
        a zero last word shows the zeroing write
  small SZ CSSZ         lean_alloc_small_object_core(SZ): m_cs_sz
  object SZ CSSZ        lean_alloc_object(SZ): m_cs_sz
  incscalar W           lean_inc on the tagged scalar W returned (the
                        `Inc` contract's no-op arm)
  del CALL NODES FREES AFTER   lean_dec_ref (CALL dec) or lean_dec_ref_cold
        (cold) of node 0 of a graph. NODES: `,`-separated K.RC.CAP.F..., K
        the kind (c constructor, a array, s byte array, t string), CAP the
        capacity (0 for a constructor), F a field: nI node I or sW the
        tagged scalar W. FREES: the blocks freed, in order, as I.SZ (SZ the
        size passed to mi_free_size, - for mi_free). AFTER: I.RC for every
        node not freed. An empty list is -.
  copy K CALL RC OTHER CAP0 SZ CAP NEW RES FREES INRC   a copy of a byte
        array (K s) or string (K t) with RC, m_other OTHER, capacity CAP0
        and m_size SZ: CALL c is lean_copy_*_nonlinear(o, CAP), e
        lean_*_ensure_exclusive(o). NEW: `new`, or `same` when the result
        is the argument. RES: the result's header, sizes and data bytes
        after the call. FREES as for del, node 0 the argument; INRC its
        count after, or F when freed. BEFORE: the argument's header,
        sizes and data bytes before the call; AFTER: the same bytes after
        it when the argument survives beside a new result, otherwise -.
  carray CALL RC OTHER CAP0 EXP ELEMS NEW RES SAME FREES INRC ERCS
        likewise for lean_copy_expand_array_nonlinear(a, EXP) (CALL c) and
        lean_ensure_exclusive_array (e) on an array with elements ELEMS
        (fields as for del, nodes 1...). RES is the result's first 24
        bytes and its elements, each word that is node I's address
        printed as 4096 * (I + 1); SAME whether its elements are the
        argument's before the call (1). FREES as for del, node 0 the
        argument. ERCS: I.BEFORE.AFTER for each element node, AFTER F when
        it was freed. BEFORE and AFTER as for copy, the argument's first
        24 bytes and its elements, printed as RES.
  mark CALL NODES FREES AFTER REQS   lean_mark_mt (CALL mt) or
        lean_mark_persistent (per) of node 0 of a graph (milestone 5).
        NODES as for del, with more kinds: l a closure of the fields as
        its fixed arguments, h a thunk (fields m_value, m_closure), r a
        ref (m_value), k a completed task (m_value), and a field z a null
        slot. FREES as for del. AFTER: I.RC.S for every node, S 1 when
        its bytes other than m_rc are those before the call, or I.F when
        it was freed. REQS: the sizes of the operator new[] requests
        during the call (the worklist's growth), in order (- for none).
  markfail CALL NODES K AT END   the same marking in a child process whose
        K-th operator new[] request during the call fails (the real
        operator new[] asked for SIZE_MAX, which throws std::bad_alloc):
        AT the ordinal of the request the child's wrapper failed, as it
        reported it through a pipe just before (0 for none); END abort
        when the child ended by SIGABRT, ret when the call returned,
        other otherwise.
  markcaught CALL NODES K AT CAUGHT FREES AFTER   the same marking whose
        K-th operator new[] request fails, called through a C++ frame
        that catches the exception (fixtures/markcatch.cpp, `catch (...)`:
        the case the uncaught premise excludes): AT as for markfail,
        CAUGHT 1 when the exception reached that frame (0 when the call
        returned), FREES and AFTER as for mark.
  fobj K N SZ           lean_free_object of a kind K (as for del) of N
        fields or capacity N: SZ as in FREES
  num T OP A B RES OPS FREES   a big-number call (milestone 5) on the `Nat`s
        (T n) or `Int`s (T i) A and B, in decimal (B - for a unary call),
        built by lean_cstr_to_nat / lean_cstr_to_int (or lean_box): OP add,
        sub, mul, div, mod (lean_nat_add ..., or the big function itself,
        badd, bsub, bmul, bdiv, bmod), for `Int`s also ediv, emod (bediv,
        bemod), eq, lt, le (lean_nat_dec_eq ..., beq, blt, ble for the big
        ones), u64 (lean_uint64_to_nat(A)), usize (lean_usize_to_nat(A)),
        i64 (lean_int64_to_int(A)). RES: bB for a returned bool; sW for a
        returned tagged scalar W; mADDR:BYTES:KIND for a big number:
        BYTES its header, m_size, m_capacity and its m_size data bytes after
        the call; KIND `new`, or aI when it is operand I (0 for A, 1 for
        B). OPS the big operands' I.ADDR.EXTENT.RC.RC' (their address,
        extent, and count before and after the call), or -, whatever the
        result; FREES the number of frees during the call. The later
        records repeat some calls with the big operands' counts set to
        other values first (multi-threaded, persistent, stuck, at the
        sticky-drop threshold and just above it, and 2^30 either side).
        Milestone 5's other entry points use the same record: OP succ,
        land, lor, lxor, shiftl, shiftr (the inline lean_nat_* functions)
        and bsucc, bland, blor, bxor, bshiftl, bshiftr (lean_nat_big_*),
        pow, gcd (lean_nat_pow, lean_nat_gcd), for `Int`s neg and bneg
        (lean_int_neg, lean_int_big_neg), cstr (lean_cstr_to_nat or
        lean_cstr_to_int of the C string A, recorded as written), and
        bdec (lean_nat_big_to_decimal(A)), whose RES is tADDR:BYTES:KIND
        with BYTES the string's header, m_size, m_capacity, m_length and
        its m_size bytes. The rest (LeanObjectModel.BigNumMore): omul
        (lean_nat_overflow_mul on the machine words A and B), divx and
        bdivx (lean_nat_div_exact, lean_int_div_exact and the big ones),
        powmod (lean_nat_powmod(A, E, M), B written E:M, OPS up to three
        operands), log2, tz (lean_nat_trailing_zeros, for `Int`s
        lean_int_trailing_zeros), size, hash and bhash (lean_nat_size_in_bytes,
        lean_nat_hash, lean_nat_big_hash, whose RES is wW, the returned
        word), nonneg and bnonneg (lean_int_dec_nonneg, lean_int_big_nonneg),
        btoint, bint and inttoint (lean_big_size_t_to_int,
        lean_big_int_to_int, lean_int_to_int of the machine integer A).
  own OP X RC RES AFTER FREES   an owned conversion (LeanObjectModel.BigNumMore)
        of the operand built from X, its count set to RC first (- for a
        tagged scalar): toint (lean_nat_to_int), tonat and btonat
        (lean_int_to_nat, lean_big_int_to_nat), dec
        (lean_decode_decimal_lit of the string whose bytes X are in hex, -
        for none). RES as num's, KIND a0 only for the operand itself when
        it survives; for dec s1, or cADDR:BYTES:FIELD with BYTES the
        constructor's 16 bytes and FIELD its field as num's RES. AFTER the
        operand's count after the call, F when it was freed, - for a
        scalar; FREES the number of frees.
  thunk VIA CODE TRC CRC CALLS FREES VAL CLO RET TRC' CRC' VRC AGAIN INSIDE OWN   a
        thunk of a fresh closure of CODE (arity 1, no fixed arguments,
        count CRC: 1 exclusive, 2 shared) with count TRC, forced by
        lean_thunk_get (VIA g) or lean_thunk_get_own (VIA o). CALLS and
        FREES as for apply (node 0 the closure, node 1 the thunk); VAL
        the thunk's m_value after (sW, or r:CODE.ARITY.NFIXED for the
        closure the code returned, r! if its bytes after m_rc changed
        since its allocation), CLO its m_closure, RET whether the result is m_value
        and the thunk's header bytes other than m_rc are unchanged (1); TRC' the thunk's count after, CRC' the closure's (F freed, ? if
        its bytes after m_rc changed);
        VRC the value's count after (- for a scalar); AGAIN a second
        lean_thunk_get: CALLS.FREES.SAME (- for no calls; the frees
        logged; whether it returned the same word, 1; whether both slots,
        the header bytes other than m_rc, a heap value's bytes other
        than m_rc and a surviving closure's count and bytes are unchanged, 1;
        OWN the value's count after a further lean_thunk_get_own (- for
        a scalar; ? if it returned another word or changed anything
        else: a free, a slot, a header byte, a closure, another count); the thunk's and the value's counts after it, as
        TRC' and VRC); INSIDE the
        thunk's m_value.m_closure.CRC when the code ran (CRC a shared
        closure's count then, - for an exclusive one). The codes thr and
        thc return lean_box(0x77) and a fresh closure of rec1.
  iowait KIND TRC VRC RES TRC' VRC' FREES KEPT   lean_io_wait of a
        completed task (lean_task_pure) of count TRC (single- or, through
        lean_mark_mt, multi-threaded, its value then too) whose value is
        a tagged scalar (KIND s, VRC -) or a string of count VRC (KIND
        t): RES same when it returns the value, TRC' and VRC' the counts
        after, FREES as for del (node 0 the task, node 1 the value), KEPT
        1 when the task still holds its value and a null m_imp, its
        header bytes other than m_rc and a string value's bytes other
        than m_rc are unchanged.
        A big-number call that changes a borrowed operand's bytes other
        than m_rc fails the run, as one that frees it does.
  apply VIA CODE AR NF RC N CALLS FREES FIXRC FRC RES   an application
        to N arguments lean_box(0x100 + i), through lean_apply_N (VIA k,
        N = 1, 2, 3) or lean_apply_n (VIA n; lean_apply_m above 16), of a
        closure of CODE (the table's name for the code it was built with),
        arity AR, with NF fixed arguments (nodes 1..NF, fresh strings) and
        count RC (1 exclusive, 2 shared); or, for CODE -, of the tagged
        scalar lean_box(0), the first argument a fresh string (node 1).
        CALLS the code calls in order, NAME@K:ARGS (K the frees logged
        before the call; an argument nI or sW), - for none; FREES as for
        del, node 0 the closure; FIXRC I.RC for each fixed node after; FRC
        the closure's count after, F if freed, - for a scalar; frees are
        labelled by lifetime, r the closure a code returned; RES the
        result, sW or cNAME.ARITY.CSSZ.RC.ARGS for a closure. The codes
        (rec1, rec2, rec3, recm of arity 18) return lean_box(0x77) and keep
        their arguments; ov2 and ovm (arity 17) return a fresh closure of
        rec1 with no fixed arguments.
  apchain VIA CODE AR NF RC N1 N2 CALLS FREES FRC RES   an application
        with tagged-scalar captures and arguments, in one or two steps:
        a closure of CODE, arity AR, count RC, with NF fixed arguments
        lean_box(0x80 + j) (lean_box(0), an erased argument, when NF = 1),
        applied through lean_apply_N (VIA k) or lean_apply_n (VIA n) to N1
        arguments lean_box(0x100 + i) (lean_box(0) for i = 0), then, when
        N2 > 0, the result applied to the next N2 (under-application
        followed by saturation, over-application or another
        under-application). CALLS, FREES (the closure the first step's
        fix_args built labelled 1), FRC and RES as for apply.
  mframe ADDR EXT       a live object (two: a constructor and a string)
        the allocator calls below must leave alone, its address and extent
  malloc SZ ADDR USABLE NFREES FRAME   mi_malloc(SZ): the address (0 for
        null), mi_usable_size (- for null), the frees logged during the
        call, and whether the mframe objects and every earlier block
        (each filled with its own byte, all kept live to the end of the
        run) are unchanged (1). Sizes from 1 to 2^20, six of 0, and three
        too large (SIZE_MAX, PTRDIFF_MAX + 1, 2^62)
  mifree CALL SZ FREES FRAME   mi_free (CALL f) or mi_free_size (s) of a
        raw block of SZ bytes from mi_malloc, between two more of its
        size: FREES as for del (node 0 the block, 1 and 2 its
        neighbours), FRAME whether the neighbours and the mframe objects
        are unchanged (1)
  heartbeat N NFREES FRAME   lean_inc_heartbeat N times, likewise
  panic NAME STATUS     a panic entry point called in a child process:
        exit:N or signal:N, or returned when the call came back. NAME oom
        (lean_internal_panic_out_of_memory), overflow
        (lean_internal_panic_overflow), internal (lean_internal_panic),
        mulchecked and addchecked (lean.h's lean_usize_mul_checked and
        lean_usize_add_checked overflowing), allocobject
        (lean_alloc_object of 2^62 bytes, its out-of-memory arm)
  incobj RC RC' BEFORE AFTER   lean_inc of a constructor (one field
        lean_box(5), eight scalar bytes 01..08) at count RC: its 24 bytes
        before and after
  tget VK TRC OBJ VAL RES FREES OBJ' VAL'   lean_thunk_get of a forced
        thunk (lean_thunk_pure, node 0) holding lean_box(7) (VK s) or the
        string "hi" (VK t, node 1), at count TRC (1, 2, or through
        lean_mark_mt or lean_mark_persistent, with its value): OBJ its
        header and two slots, each slot printed as for carray (a node's
        address as 4096 * (I + 1)), VAL the value's bytes (- for a
        scalar), RES the result (nI or sW), FREES as for del, OBJ' and
        VAL' the same bytes after
  taskget VK TRC OBJ VAL RES FREES OBJ' VAL'   likewise for lean_task_get
        of a completed task (lean_task_pure): its slots m_value and m_imp
  rcrun NODES EXT STEP...   an RC run on a graph (NODES as for del) with
        the external references EXT (I.K: K references to node I, the
        fixture's): each STEP OP/FREES/AFTER, OP iN (lean_inc), dN
        (lean_dec) or cN (lean_dec_ref_cold) of node N, FREES as for del,
        AFTER I.RC for every node still live after the step
  bk NAME BEFORE AFTER RES KIDS OPS FREES   a call on one object
        argument (ASSUMED-BACKING-C, `backing`): its description before
        and after (F freed), the result's (= the argument) with its
        freshness, the objects the result reaches, each borrowed
        operand's descriptions before and after, the frees as for del;
        an object's description K.RC.E.SZ.CAP.BLK.U (`bk_desc`)
  bkg NAME SRC RES EXTRA FREES   a deep copy, max sharing or compaction
        of a graph: each source node's descriptions before and after
        (D/D'), the objects reachable from the result with their
        identities and slots, those reachable from a returned state, the
        frees (`bkg_end2`)
  bkgstate NAME SAME   whether a second stateful max sharing on the
        returned state gives the first call's root
  bktask WORKER VALUE   whether a spawned task ran on a worker and gave
        its value
*/
#include <lean/lean.h>
#include <stdio.h>
#include <limits.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/wait.h>
#include <signal.h>
#include <sys/prctl.h>
#include <errno.h>
#include <pthread.h>

void lean_initialize_runtime_module(void);
/* Not declared by lean.h: the export of `NumRepr.decodeDecimalLit`
   (Init/Data/Nat/BigRuntime.lean:475-476), which `@[extern]` code calls
   with this prototype (an owned `String`, an owned `Option Nat`). */
lean_object *lean_decode_decimal_lit(lean_object *s);
lean_object *initialize_Init(uint8_t builtin);

static void hex(const void *p, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", ((const unsigned char *)p)[i]);
}

/* The frees the runtime makes, through the linker's --wrap: each call to
   mi_free or mi_free_size from the runtime library is logged while
   `logging` is set. Addresses are kept as integers, saved before the
   free ends the block's lifetime, and compared only as integers. */
void __real_mi_free(void *p);
void __real_mi_free_size(void *p, size_t n);
enum { MAXLOG = 1 << 16 };
static int logging, nlog;
static uintptr_t logp[MAXLOG];
static long long logsz[MAXLOG];
static void note(void *p, long long n) {
    if (!logging) return;
    /* a full log would hide later frees: fail at once */
    if (nlog == MAXLOG) { fprintf(stderr, "contracts: the free log is full\n"); exit(1); }
    logp[nlog] = (uintptr_t)p; logsz[nlog] = n; nlog++;
}
/* Were mi_free_size's inner mi_free call wrapped, it would be the same
   free, not logged again (it is not: the call is inside mimalloc.cpp.o);
   per thread, as task workers free too. */
static _Thread_local int inner;
#if defined(MUTATE_RCNOFREE) || defined(MUTATE_DELNOFREE)
/* fixtures.sh's self-test: the free of this block logged but not made */
static uintptr_t nofree;
#define NOFREE(p) if ((uintptr_t)(p) == nofree) return
#else
#define NOFREE(p) (void)0
#endif
static void blk_del(void *p);
void __wrap_mi_free(void *p) { if (!inner) note(p, -1); if (!inner) { NOFREE(p); } blk_del(p); __real_mi_free(p); }
void __wrap_mi_free_size(void *p, size_t n) {
    note(p, (long long)n);
    NOFREE(p);
    blk_del(p);
    inner = 1; __real_mi_free_size(p, n); inner = 0;
}

/* The allocator's records (`AllocView.blocks`) for the `bk` and `bkg`
   records, through the linker's --wrap: every block mi_malloc returns
   (lean_alloc_object, object.cpp:366, through which lean.h allocates
   every array, scalar array, string and closure), and every block
   lean_alloc_small_object_core returns (mimalloc.cpp:39, through which
   lean.h allocates every small constructor, thunk, ref, task and
   promise), from the runtime library, the Lean library or this file,
   kept with its requested size until mi_free or mi_free_size frees it,
   from any thread (a lock, as task workers allocate too). An
   open-addressed table, deletion by backward shift. */
void *__real_mi_malloc(size_t n);
lean_object *__real_lean_alloc_small_object_core(unsigned sz);
enum { BLKBITS = 22, BLKCAP = 1 << BLKBITS };
static uintptr_t blkp[BLKCAP];
static size_t blkszs[BLKCAP];
/* each block's allocation number, from 1 in allocation order */
static unsigned long long blkseqs[BLKCAP], blkseq;
static char blklock;
static int blkn;
static size_t blk_slot(uintptr_t a) { return (size_t)((a >> 4) * 0x9e3779b97f4a7c15ull >> (64 - BLKBITS)); }
static void blk_lock(void) { while (__atomic_test_and_set(&blklock, __ATOMIC_ACQUIRE)) { } }
static void blk_unlock(void) { __atomic_clear(&blklock, __ATOMIC_RELEASE); }
static void blk_add(void *p, size_t n) {
    blk_lock();
    /* a full table would lose records: fail at once */
    if (blkn == BLKCAP / 2) { fprintf(stderr, "contracts: the block table is full\n"); _exit(1); }
    size_t i = blk_slot((uintptr_t)p);
    while (blkp[i] && blkp[i] != (uintptr_t)p) i = (i + 1) & (BLKCAP - 1);
    if (!blkp[i]) blkn++;
    blkp[i] = (uintptr_t)p; blkszs[i] = n; blkseqs[i] = ++blkseq;
    blk_unlock();
}
void *__wrap_mi_malloc(size_t n) {
    void *p = __real_mi_malloc(n);
    if (p) blk_add(p, n);
    return p;
}
lean_object *__wrap_lean_alloc_small_object_core(unsigned sz) {
    lean_object *o = __real_lean_alloc_small_object_core(sz);
    blk_add(o, sz);
    return o;
}
static void blk_del(void *p) {
    blk_lock();
    size_t i = blk_slot((uintptr_t)p);
    while (blkp[i] && blkp[i] != (uintptr_t)p) i = (i + 1) & (BLKCAP - 1);
    if (blkp[i]) {
        blkn--;
        /* backward shift: move each later entry of the run back into the
           hole when its home slot does not lie after the hole */
        size_t j = i;
        for (;;) {
            blkp[i] = 0;
            for (;;) {
                j = (j + 1) & (BLKCAP - 1);
                if (!blkp[j]) { blk_unlock(); return; }
                size_t h = blk_slot(blkp[j]);
                if (i <= j ? (h <= i || h > j) : (h <= i && h > j)) break;
            }
            blkp[i] = blkp[j]; blkszs[i] = blkszs[j]; blkseqs[i] = blkseqs[j]; i = j;
        }
    }
    blk_unlock();
}
/* The size mi_malloc was asked for at the block starting at p, 0 when
   no live block of mi_malloc starts there. */
static size_t blk_size(const void *p) {
    blk_lock();
    size_t i = blk_slot((uintptr_t)p), r = 0;
    while (blkp[i] && blkp[i] != (uintptr_t)p) i = (i + 1) & (BLKCAP - 1);
    if (blkp[i]) r = blkszs[i];
    blk_unlock();
    return r;
}
/* The allocation number of the live block starting at p (0 for none),
   and the number of the last allocation so far. */
static unsigned long long blk_seq(const void *p) {
    blk_lock();
    size_t i = blk_slot((uintptr_t)p);
    unsigned long long r = 0;
    while (blkp[i] && blkp[i] != (uintptr_t)p) i = (i + 1) & (BLKCAP - 1);
    if (blkp[i]) r = blkseqs[i];
    blk_unlock();
    return r;
}
static unsigned long long blk_now(void) {
    blk_lock();
    unsigned long long r = blkseq;
    blk_unlock();
    return r;
}

/* The worklist's growth, through the linker's --wrap: each operator
   new[] (`_Znam`) request from the runtime library is logged while
   `newlog` is set, and the `newfail`-th fails as the real one fails,
   asked for SIZE_MAX, after writing its ordinal to `newfd` (when not
   -1), so that the parent of a `markfail` child knows which failed. */
void *__real__Znam(size_t n);
enum { MAXNEW = 64 };
static int newlog, nnew, newfail, newfd = -1, newfailed;
static size_t newsz[MAXNEW];
/* the depth of wrapped operator new calls, so that one the C++ library
   makes inside another (the pinned libc++'s new[] tail-calls its new,
   which the linker routes to __wrap__Znwm) is the outer call's, not
   counted again. NEWCALL raises it for the scope of the real call and
   lowers it on leaving the scope, by a return or by the exception a
   refused request throws (a cleanup, which runs on unwinding:
   fixtures.sh compiles this file with -fexceptions). */
static int newdepth;
static void newdepth_down(int *unused) { (void)unused; newdepth--; }
#define NEWCALL(call) \
    do { __attribute__((cleanup(newdepth_down))) int newguard_ = (newdepth++, 0); \
         (void)newguard_; return call; } while (0)
void *__wrap__Znam(size_t n) {
    if (newlog && newdepth == 0) {
        if (nnew == MAXNEW) { fprintf(stderr, "contracts: the new[] log is full\n"); exit(1); }
        newsz[nnew++] = n;
        if (newfail == nnew) {
            newfailed = nnew;
            if (newfd >= 0 && write(newfd, &nnew, sizeof nnew) != sizeof nnew) _exit(3);
            NEWCALL(__real__Znam(SIZE_MAX));
        }
    }
    NEWCALL(__real__Znam(n));
}

/* Every other operator new and new[] (plain, nothrow, aligned, aligned
   nothrow), through the linker's --wrap: a marking's only C++
   allocation is its worklist's growth, `new char[]` (_Znam; SPILLSERVE,
   docs/TRUST.md), so one of these called while `newlog` is set, other
   than inside a wrapped call, fails the run (in a markfail child, its
   end is then "other", not "abort"). */
static void othernew(const char *name) {
    if (newlog && newdepth == 0) {
        fprintf(stderr, "contracts: %s called during a marking\n", name);
        exit(1);
    }
}
void *__real__Znwm(size_t n);
void *__real__ZnamRKSt9nothrow_t(size_t n, const void *t);
void *__real__ZnwmRKSt9nothrow_t(size_t n, const void *t);
void *__real__ZnamSt11align_val_t(size_t n, size_t a);
void *__real__ZnwmSt11align_val_t(size_t n, size_t a);
void *__real__ZnamSt11align_val_tRKSt9nothrow_t(size_t n, size_t a, const void *t);
void *__real__ZnwmSt11align_val_tRKSt9nothrow_t(size_t n, size_t a, const void *t);
#define WRAPNEW(name, params, args) \
    void *__wrap_##name params { \
        othernew(#name); \
        NEWCALL(__real_##name args); \
    }
WRAPNEW(_Znwm, (size_t n), (n))
WRAPNEW(_ZnamRKSt9nothrow_t, (size_t n, const void *t), (n, t))
WRAPNEW(_ZnwmRKSt9nothrow_t, (size_t n, const void *t), (n, t))
WRAPNEW(_ZnamSt11align_val_t, (size_t n, size_t a), (n, a))
WRAPNEW(_ZnwmSt11align_val_t, (size_t n, size_t a), (n, a))
WRAPNEW(_ZnamSt11align_val_tRKSt9nothrow_t, (size_t n, size_t a, const void *t), (n, a, t))
WRAPNEW(_ZnwmSt11align_val_tRKSt9nothrow_t, (size_t n, size_t a, const void *t), (n, a, t))
/* Start logging a marking's allocations: no wrapped call is active. */
static void newstart(void) {
    if (newdepth != 0) { fprintf(stderr, "contracts: operator new depth %d at a marking\n", newdepth); exit(1); }
    newlog = 1;
}
static void news(void) {
    if (nnew == 0) { printf(" -"); return; }
    for (int i = 0; i < nnew; i++) printf("%s%zx", i ? "," : " ", newsz[i]);
}

/* Print the logged frees as I.SZ, I the index of the block in `addrs`
   (the objects' addresses, saved before the call). */
static void frees(const uintptr_t *addrs, int n) {
    if (nlog == 0) { printf(" -"); return; }
    for (int i = 0; i < nlog; i++) {
        int k = -1;
        for (int j = 0; j < n; j++) if (addrs[j] == logp[i]) k = j;
        printf("%s", i ? "," : " ");
        if (k < 0) printf("?"); else printf("%d", k);
        if (logsz[i] < 0) printf(".-"); else printf(".%llx", logsz[i]);
    }
}

static int was_freed(uintptr_t a) {
    for (int i = 0; i < nlog; i++) if (logp[i] == a) return 1;
    return 0;
}

/* A graph node: kind, count, capacity and fields (>= 0 a node, NUL a
   null slot, otherwise < 0 the tagged scalar -f). */
enum { MAXF = 80, MAXN = 80 };
typedef struct { char kind; int rc; unsigned cap; int nf; long long f[MAXF]; } node;
#define NUL (-(1LL << 62))

static lean_object *dummy_fn(lean_object *x) { return x; }

static lean_object *sealed(unsigned sz, uint8_t tag) {
    lean_object *o = lean_alloc_small_object(sz);
    memset((char *)o + sizeof(lean_object), 0, sz - sizeof(lean_object));
    lean_set_st_header(o, tag, 0);
    return o;
}

/* The bytes of a node that its representation reads (header, sizes,
   fields or data), and its whole extent, from the node's description
   rather than its header, so that a corrupted header cannot widen a
   read. */
static size_t node_used(char kind, unsigned nf, unsigned cap) {
    switch (kind) {
    case 'c': case 'a': return (kind == 'c' ? 8 : sizeof(lean_array_object)) + 8 * (size_t)nf;
    case 's': return sizeof(lean_sarray_object) + (cap < 3 ? cap : 3);
    default: return sizeof(lean_string_object) + 3;
    }
}
static size_t node_extent(char kind, unsigned nf, unsigned cap) {
    switch (kind) {
    case 'c': return 8 + 8 * (size_t)nf;
    case 'a': return sizeof(lean_array_object) + 8 * (size_t)cap;
    case 's': return sizeof(lean_sarray_object) + cap;
    default: return sizeof(lean_string_object) + cap;
    }
}

/* A node: its spare capacity (an array's slots past its size, a byte
   array's or a string's bytes past its data) filled with 0x5a, so that
   a write there shows. */
static lean_object *mk(char kind, unsigned nf, unsigned cap) {
    lean_object *o;
    switch (kind) {
    case 'c': return lean_alloc_ctor(0, nf, 0);
    case 'a': o = lean_alloc_array(nf, cap); break;
    case 's': {
        size_t sz = cap < 3 ? cap : 3;
        o = lean_alloc_sarray(1, sz, cap);
        memcpy(lean_sarray_cptr(o), "abc", sz);
        break;
    }
    case 'l': return lean_alloc_closure((void *)dummy_fn, nf + 1, nf);
    case 'h': return sealed(sizeof(lean_thunk_object), LeanThunk);
    case 'r': return sealed(sizeof(lean_ref_object), LeanRef);
    case 'k': return sealed(sizeof(lean_task_object), LeanTask);
    default:
        o = lean_alloc_string(3, cap, 2);
        memcpy((char *)lean_string_cstr(o), "hi", 3);
    }
    size_t u = node_used(kind, nf, cap), e = node_extent(kind, nf, cap);
    memset((unsigned char *)o + u, 0x5a, e - u);
    return o;
}

static int block_live(const void *p);
static void view_before(void);
static int canary_same(void);
static lean_object *canary[2];
static void view_after(uintptr_t r, const uintptr_t *addrs, int n);
static void view_print(void);
static void hexlive(lean_object *const *objs, const node *g, const int *dead, const uintptr_t *addrs, int n);

/* The object's initialized bytes, for the marking's frame check: an
   array's, byte array's or string's whole extent, its spare capacity
   included (`mk` fills it). */
static size_t objsize(char kind, unsigned nf, unsigned cap) {
    switch (kind) {
    case 'c': case 'a': case 's': case 't': return node_extent(kind, nf, cap);
    case 'l': return sizeof(lean_closure_object) + 8 * nf;
    case 'h': return sizeof(lean_thunk_object);
    case 'r': return sizeof(lean_ref_object);
    case 'k': return sizeof(lean_task_object);
    default: return 0;
    }
}

static void setf(char kind, lean_object *o, int j, lean_object *w) {
    switch (kind) {
    case 'c': lean_ctor_set(o, j, w); break;
    case 'l': lean_closure_set(o, j, w); break;
    case 'h': if (j == 0) lean_to_thunk(o)->m_value = w; else lean_to_thunk(o)->m_closure = w; break;
    case 'r': lean_to_ref(o)->m_value = w; break;
    case 'k': lean_to_task(o)->m_value = w; break;
    default: lean_array_set_core(o, j, w);
    }
}

static void build(const node *g, int n, lean_object **objs) {
    for (int i = 0; i < n; i++) objs[i] = mk(g[i].kind, g[i].nf, g[i].cap);
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < g[i].nf; j++) {
            long long f = g[i].f[j];
            lean_object *w = f == NUL ? NULL : f >= 0 ? objs[f] : (lean_object *)(size_t)(-f);
            setf(g[i].kind, objs[i], j, w);
        }
        objs[i]->m_rc = g[i].rc;
    }
}

static void print_nodes(const node *g, int n) {
    for (int i = 0; i < n; i++) {
        printf("%s%c.%d.%x", i ? "," : "", g[i].kind, g[i].rc, g[i].cap);
        for (int j = 0; j < g[i].nf; j++) {
            long long f = g[i].f[j];
            if (f == NUL) printf(".z");
            else if (f >= 0) printf(".n%lld", f);
            else printf(".s%llx", -f);
        }
    }
}

/* The del record of a drop of node 0 of the built objects `objs`,
   described by `g` (their counts as they are at the call). */
static void drop_record(const char *call, const node *g, int n, lean_object **objs) {
    uintptr_t addrs[8];
    for (int i = 0; i < n; i++) addrs[i] = (uintptr_t)objs[i];
    printf("del %s ", call);
    print_nodes(g, n);
    int frame0 = canary_same();
    view_before();
    nlog = 0; logging = 1;
#ifdef MUTATE_DELNOFREE
    nofree = addrs[0];
#endif
    if (call[0] == 'd') lean_dec_ref(objs[0]); else lean_dec_ref_cold(objs[0]);
#ifdef MUTATE_DELNOFREE
    nofree = 0;
#endif
    logging = 0;
#ifdef MUTATE_DELFRAME
    /* fixtures.sh's self-test: a deletion that writes the frame */
    ((unsigned char *)canary[1])[sizeof(lean_string_object)] ^= 1;
#endif
    view_after(0, addrs, n);
    frees(addrs, n);
    /* a node is read only while the log does not show it freed and the
       heap has its block in use */
    int dead[8], gone = 0;
    for (int i = 0; i < n; i++) {
        dead[i] = was_freed(addrs[i]) || !block_live((void *)addrs[i]);
        gone |= dead[i] != was_freed(addrs[i]);
    }
    int any = 0;
    for (int i = 0; i < n; i++) {
        if (dead[i]) continue;
        /* not freed: the object is still live, so its pointer is valid */
        printf("%s%d.%d", any ? "," : " ", i, objs[i]->m_rc);
        any = 1;
    }
    if (!any) printf(" -");
    /* and the survivors' bytes, as rcrun records them; then the nodes
       in use (- for none), the view's change, and whether the canaries
       are unchanged (1) */
    printf(" ");
    hexlive(objs, g, dead, addrs, n);
    any = 0;
    for (int i = 0; i < n; i++) {
        if (block_live((void *)addrs[i])) { printf("%s%d", any ? "," : " ", i); any = 1; }
    }
    if (!any) printf(" -");
    view_print();
    if (gone) printf("!");
    printf(" %d\n", frame0 && canary_same());
#ifdef MUTATE_DELFRAME
    ((unsigned char *)canary[1])[sizeof(lean_string_object)] ^= 1;
#endif
}

static void graph(const char *call, const node *g, int n) {
    lean_object *objs[8];
    build(g, n, objs);
    drop_record(call, g, n, objs);
}

/* A drop on a graph lean_mark_mt has shared (milestone 5): build the
   graph, mark it from node 0, take `incs` further references to node
   `inc` (lean_inc_ref, the references another thread would hold; inc -1
   for none), then record the drop of node 0 as a del record of the
   counts the runtime left, which the del check reads as its graph. The
   check covers the count-and-free projection of DropBy (which nodes are
   freed, the survivors' counts), not the survivors' other bytes. */
static void markdrop(const char *call, const node *g, int n, int inc, int incs) {
    lean_object *objs[8];
    node m[8];
    build(g, n, objs);
    lean_mark_mt(objs[0]);
    /* every node is reachable from node 0: the marking must have made
       each single-threaded one multi-threaded and left each already
       multi-threaded one as it was, or the record would not test the
       multi-threaded paths */
    for (int i = 0; i < n; i++)
        if (g[i].rc > 0 ? objs[i]->m_rc >= 0 : objs[i]->m_rc != g[i].rc) {
            fprintf(stderr, "contracts: markdrop node %d at %d after the marking\n", i, objs[i]->m_rc);
            exit(1);
        }
    for (int k = 0; inc >= 0 && k < incs; k++) lean_inc_ref(objs[inc]);
    for (int i = 0; i < n; i++) { m[i] = g[i]; m[i].rc = objs[i]->m_rc; }
    drop_record(call, m, n, objs);
}

/* A marking: build the graph as for del, save every node's bytes, mark
   from node 0 with the free log on, and print the frees and every node's
   count after, and whether its other bytes are unchanged (a node freed
   is not read). Nothing is freed: the marked objects leak. */
static void mark(const char *call, const node *g, int n) {
    static lean_object *objs[MAXN];
    static uintptr_t addrs[MAXN];
    static unsigned char before[MAXN][8 + 8 * MAXF + 64];
    static size_t sz[MAXN];
    if (n > MAXN) { fprintf(stderr, "contracts: mark graph too big\n"); exit(1); }
    build(g, n, objs);
    for (int i = 0; i < n; i++) {
        addrs[i] = (uintptr_t)objs[i];
        sz[i] = objsize(g[i].kind, g[i].nf, g[i].cap);
        if (sz[i] > sizeof before[i]) { fprintf(stderr, "contracts: mark node too big\n"); exit(1); }
        memcpy(before[i], objs[i], sz[i]);
    }
    printf("mark %s ", call);
    print_nodes(g, n);
    nlog = 0; logging = 1; nnew = 0; newstart();
#ifdef MUTATE_MARKNEW
    /* fixtures.sh's self-test: an operator new during a marking, called
       by its own symbol, so through the linker's --wrap, and through a
       volatile pointer, so the compiler cannot drop the unused call */
    { extern void *_Znwm(size_t); void *(*volatile f)(size_t) = _Znwm; (void)f(8); }
#endif
    if (call[0] == 'm') lean_mark_mt(objs[0]); else lean_mark_persistent(objs[0]);
    newlog = 0; logging = 0;
#ifdef MUTATE_MARKSPARE
    /* fixtures.sh's self-test: a marking that writes an array's spare slot */
    for (int i = 0; i < n; i++)
        if (g[i].kind == 'a' && g[i].cap > (unsigned)g[i].nf)
            ((unsigned char *)objs[i])[sizeof(lean_array_object) + 8 * g[i].nf] ^= 1;
#endif
    frees(addrs, n);
    for (int i = 0; i < n; i++) {
        if (was_freed(addrs[i])) { printf("%s%d.F", i ? "," : " ", i); continue; }
        int same = memcmp((char *)before[i] + 4, (char *)objs[i] + 4, sz[i] - 4) == 0;
        printf("%s%d.%d.%d", i ? "," : " ", i, objs[i]->m_rc, same);
    }
    news();
    printf("\n");
}

/* A marking whose k-th worklist growth fails, in a child process: its
   end, which the contracts allow to be an abort only. */
static void markfail(const char *call, const node *g, int n, int k) {
    static lean_object *objs[MAXN];
    int pfd[2];
    if (pipe(pfd) != 0) { perror("pipe"); exit(1); }
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(1); }
    if (pid == 0) {
        close(pfd[0]);
        newfd = pfd[1];
        /* the child: std::terminate's message is not part of the record,
           and its abort dumps no core */
        prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
        int nul = open("/dev/null", O_WRONLY);
        if (nul >= 0) dup2(nul, 2);
        build(g, n, objs);
        nnew = 0; newfail = k; newstart();
        if (call[0] == 'm') lean_mark_mt(objs[0]); else lean_mark_persistent(objs[0]);
        newlog = 0;
        _exit(0);
    }
    close(pfd[1]);
    int at = 0;
    if (read(pfd[0], &at, sizeof at) != sizeof at) at = 0;
    close(pfd[0]);
    int st;
    if (waitpid(pid, &st, 0) != pid) { perror("waitpid"); exit(1); }
    printf("markfail %s ", call);
    print_nodes(g, n);
    printf(" %d %d %s\n", k, at, WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT ? "abort"
        : WIFEXITED(st) && WEXITSTATUS(st) == 0 ? "ret" : "other");
}

/* The catching frame (fixtures/markcatch.cpp). */
int lom_catch(void (*fn)(void *), void *arg);
static void mark_mt_fn(void *o) { lean_mark_mt((lean_object *)o); }
static void mark_per_fn(void *o) { lean_mark_persistent((lean_object *)o); }

/* A marking whose k-th worklist growth fails, called through a frame
   that catches std::bad_alloc: the counts written before the failure,
   and every other byte of the graph's nodes. */
static void markcaught(const char *call, const node *g, int n, int k) {
    static lean_object *objs[MAXN];
    static uintptr_t addrs[MAXN];
    static unsigned char before[MAXN][8 + 8 * MAXF + 64];
    static size_t sz[MAXN];
    build(g, n, objs);
    for (int i = 0; i < n; i++) {
        addrs[i] = (uintptr_t)objs[i];
        sz[i] = objsize(g[i].kind, g[i].nf, g[i].cap);
        memcpy(before[i], objs[i], sz[i]);
    }
    printf("markcaught %s ", call);
    print_nodes(g, n);
    nlog = 0; logging = 1; nnew = 0; newfail = k; newfailed = 0; newstart();
    int caught = lom_catch(call[0] == 'm' ? mark_mt_fn : mark_per_fn, objs[0]);
    newlog = 0; newfail = 0; logging = 0;
    printf(" %d %d %d", k, newfailed, caught);
    frees(addrs, n);
    for (int i = 0; i < n; i++) {
        if (was_freed(addrs[i])) { printf("%s%d.F", i ? "," : " ", i); continue; }
        int same = memcmp((char *)before[i] + 4, (char *)objs[i] + 4, sz[i] - 4) == 0;
        printf("%s%d.%d.%d", i ? "," : " ", i, objs[i]->m_rc, same);
    }
    printf("\n");
}

/* The large markings (past the worklist's 16 inline slots): node 0 of a
   graph `g` of `n` nodes, marked and, for each growth the marking made,
   marked again in a child whose growth fails there, and again with that
   growth failing under a catching frame. */
static void bigmark(const char *call, const node *g, int n) {
    mark(call, g, n);
    int reqs = nnew;
    for (int k = 1; k <= reqs; k++) markfail(call, g, n, k);
    for (int k = 1; k <= reqs; k++) markcaught(call, g, n, k);
}

/* A constructor node of `nf` fields, all the scalar `s` (a field index
   i < nn may instead refer to node r[i]). */
static node cnode(int rc, int nf, long long s) {
    node x = {'c', rc, 0, nf, {0}};
    for (int j = 0; j < nf; j++) x.f[j] = s;
    return x;
}

static void hexobj(lean_object *o, size_t n) { printf(" "); hex(o, n); }

/* A byte array (K s) or string (K t) copy. The result's bytes (header,
   sizes, data) are printed whether it is new or the argument (`same`),
   so that a reused argument is checked against what was built. */
static void copy(char k, char call, int rc, int mark, unsigned cap0, unsigned cap) {
    lean_object *o;
    size_t sz;
    if (k == 's') {
        sz = cap0 < 5 ? cap0 : 5;
        o = lean_alloc_sarray(1, sz, cap0);
        for (size_t i = 0; i < sz; i++) lean_sarray_cptr(o)[i] = (uint8_t)(37 * i + 5);
        if (mark) lean_sarray_mark_linear_core(o);
    } else {
        sz = cap0 < 5 ? cap0 : 5;
        o = lean_alloc_string(sz, cap0, sz - 1);
        for (size_t i = 0; i + 1 < sz; i++) ((char *)lean_string_cstr(o))[i] = (char)('a' + i);
        ((char *)lean_string_cstr(o))[sz - 1] = 0;
        if (mark) lean_string_mark_linear_core(o);
    }
    o->m_rc = rc;
    unsigned other = o->m_other;
    uintptr_t ain = (uintptr_t)o;
    size_t on = (k == 's' ? sizeof(lean_sarray_object) : sizeof(lean_string_object)) + sz;
    unsigned char snap[64];
    memcpy(snap, o, on);
    nlog = 0; logging = 1;
    lean_object *r;
    if (k == 's') r = call == 'c' ? lean_copy_sarray_nonlinear(o, cap) : lean_sarray_ensure_exclusive(o);
    else r = call == 'c' ? lean_copy_string_nonlinear(o, cap) : lean_string_ensure_exclusive(o);
    logging = 0;
    int same = (uintptr_t)r == ain;
    printf("copy %c %c %d %x %x %zx %x %s", k, call, rc, other, cap0, sz, call == 'c' ? cap : cap0,
           same ? "same" : "new");
    hexobj(r, on);
    frees(&ain, 1);
    int live = !was_freed(ain);
    if (live) printf(" %d", o->m_rc); else printf(" F");
    hexobj((lean_object *)snap, on);
    if (live && !same) hexobj(o, on); else printf(" -");
    printf("\n");
}

/* An array's bytes: its first 24 bytes, then its `n` element words, each
   word that is the address of a node I (saved before the call) printed
   as that node's address in the checker's numbering, 4096 * (I + 1), a
   tagged scalar (odd) as it is, and any other word as `?`, which no
   checker reading accepts. */
static void hexarray(const unsigned char *p, int n, const uintptr_t *addrs, int nn) {
    printf(" ");
    hex(p, sizeof(lean_array_object));
    for (int j = 0; j < n; j++) {
        uintptr_t w;
        memcpy(&w, p + sizeof(lean_array_object) + (size_t)j * sizeof(w), sizeof(w));
        int known = (w & 1) != 0;
        for (int i = 1; !known && i < nn; i++)
            if (w == addrs[i]) { w = 4096 * (uintptr_t)(i + 1); known = 1; }
        if (known) hex(&w, sizeof(w)); else printf("?");
    }
}

/* An array copy, its elements given as for `graph` (nodes 1...), node I
   at count 1 + I, or node 1 at `c1` when it is nonzero. The result's
   bytes and its elements are printed, and whether its elements are the
   argument's before the call (1), whether it is new or the argument.
   The nodes' addresses are saved before the call, and a node's count is
   read after it only if the free log does not show it freed. */
static void carray(char call, int rc, int mark, unsigned cap0, int exp, const long long *el, int n,
                   int c1) {
    lean_object *objs[8];
    uintptr_t addrs[8];
    int nn = 1;
    for (int j = 0; j < n; j++) if (el[j] >= 0 && el[j] + 1 > nn) nn = (int)el[j] + 1;
    for (int i = 1; i < nn; i++) {
        objs[i] = lean_alloc_ctor(0, 0, 0);
        objs[i]->m_rc = i == 1 && c1 ? c1 : 1 + i;
        addrs[i] = (uintptr_t)objs[i];
    }
    lean_object *a = lean_alloc_array(n, cap0);
    objs[0] = a;
    for (int j = 0; j < n; j++)
        lean_array_set_core(a, j, el[j] >= 0 ? objs[el[j]] : (lean_object *)(size_t)(-el[j]));
    if (mark) lean_array_mark_linear_core(a);
    a->m_rc = rc;
    unsigned other = a->m_other;
    int before[8];
    for (int i = 1; i < nn; i++) before[i] = objs[i]->m_rc;
    uintptr_t elems[8];
    for (int j = 0; j < n; j++) elems[j] = (uintptr_t)lean_array_get_core(a, j);
    uintptr_t ain = (uintptr_t)a;
    addrs[0] = ain;
    size_t an = sizeof(lean_array_object) + (size_t)n * sizeof(lean_object *);
    unsigned char snap[128];
    memcpy(snap, a, an);
    nlog = 0; logging = 1;
    lean_object *r = call == 'c' ? lean_copy_expand_array_nonlinear(a, exp) : lean_ensure_exclusive_array(a);
    logging = 0;
#ifdef MUTATE_RAWSLOT
    /* fixtures.sh's self-test: a surviving argument's first slot
       overwritten with a raw word equal to a node's checker address */
    if (!was_freed(ain) && (uintptr_t)r != ain && n > 0)
        lean_array_set_core(a, 0, (lean_object *)(uintptr_t)0x2000);
#endif
    printf("carray %c %d %x %x %d ", call, rc, other, cap0, call == 'c' ? exp : 0);
    for (int j = 0; j < n; j++) {
        if (el[j] >= 0) printf("%sn%lld", j ? "," : "", el[j]); else printf("%ss%llx", j ? "," : "", -el[j]);
    }
    if (n == 0) printf("-");
    printf(" %s", (uintptr_t)r == ain ? "same" : "new");
    /* the result's elements are read only when its size is the one
       expected, compared as a size_t; otherwise only its header */
    int same = lean_array_size(r) == (size_t)n;
    for (int j = 0; same && j < n; j++) same = (uintptr_t)lean_array_get_core(r, j) == elems[j];
    hexarray((const unsigned char *)r, lean_array_size(r) == (size_t)n ? n : 0, addrs, nn);
    printf(" %d", same);
    frees(addrs, nn);
    int live = !was_freed(ain);
    if (live) printf(" %d", a->m_rc); else printf(" F");
    if (nn == 1) printf(" -");
    for (int i = 1; i < nn; i++) {
        printf("%s%d.%d.", i > 1 ? "," : " ", i, before[i]);
        if (was_freed(addrs[i])) printf("F"); else printf("%d", objs[i]->m_rc);
    }
    hexarray(snap, n, addrs, nn);
    if (live && (uintptr_t)r != ain) hexarray((const unsigned char *)a, n, addrs, nn); else printf(" -");
    printf("\n");
}


/* A number result: sW, or mADDR:BYTES:KIND:OPS for a big number. The
   operands' addresses, extents and counts are recorded before the call
   (`snap`), and their counts again after it. */
static lean_object *ops[3];
static uintptr_t opaddr[3];
static size_t opext[3];
static int oprc[3];
/* The operands' bytes after m_rc through their extent: the rest of the
   header, m_size, m_capacity, the data and the spare capacity, which a
   borrowed operand keeps. */
enum { MAXOP = 4096 };
static unsigned char opbytes[3][MAXOP];
static size_t oplen[3];
static void snap3(lean_object *a, lean_object *b, lean_object *c) {
    ops[0] = a; ops[1] = b; ops[2] = c;
    for (int i = 0; i < 3; i++) {
        lean_object *x = ops[i];
        if (!x || lean_is_scalar(x)) { ops[i] = NULL; continue; }
        opaddr[i] = (uintptr_t)x; opext[i] = lean_object_byte_size(x); oprc[i] = x->m_rc;
        oplen[i] = opext[i] - 4;
        if (oplen[i] > MAXOP) { fprintf(stderr, "contracts: an operand too large to snapshot\n"); exit(1); }
        memcpy(opbytes[i], (unsigned char *)x + 4, oplen[i]);
    }
}
static void snap(lean_object *a, lean_object *b) { snap3(a, b, NULL); }
/* A borrowed operand freed by the call: fail at once, before reading a
   header that is no longer an object's. (Not the result: its block may
   be one a temporary of the call had and freed.) */
static void num_freed(uintptr_t p, const char *which) {
    if (was_freed(p)) {
        fprintf(stderr, "contracts: a big-number call freed its %s\n", which);
        fflush(stdout);
        exit(1);
    }
}
static void num_nofree(void) {
    for (int i = 0; i < 3; i++) if (ops[i]) num_freed(opaddr[i], "operand");
    /* a borrowed operand changed beyond its count: fail at once */
    for (int i = 0; i < 3; i++)
        if (ops[i] && memcmp(opbytes[i], (unsigned char *)ops[i] + 4, oplen[i])) {
            fprintf(stderr, "contracts: a big-number call changed its operand %d\n", i);
            fflush(stdout);
            exit(1);
        }
}
static void num_ops(void) {
    int any = 0;
    printf(" ");
    for (int i = 0; i < 3; i++) {
        if (!ops[i]) continue;
        printf("%s%d.%zx.%zx.%d.%d", any ? "," : "", i, (size_t)opaddr[i], opext[i], oprc[i],
            ops[i]->m_rc);
        any = 1;
    }
    printf("%s %d\n", any ? "" : "-", nlog);
}
static void num_res(lean_object *r) {
    if (lean_is_scalar(r)) { printf(" s%zx", (size_t)r); num_ops(); return; }
    printf(" m%zx:", (size_t)r); hex(r, sizeof(lean_sarray_object) + lean_sarray_size(r));
    int k = -1;
    for (int i = 0; i < 3; i++) if (ops[i] && opaddr[i] == (uintptr_t)r) k = i;
    if (k < 0) printf(":new"); else printf(":a%d", k);
    num_ops();
}
static void num_bool(int b) { printf(" b%d", b); num_ops(); }
static void num_word(uint64_t w) { printf(" w%llx", (unsigned long long)w); num_ops(); }
/* A call with its frees logged: the record's head, the call, its result. */
static const char *num_x;
#define NUM(T, OP, X, Y, A, B, CALL, OUT) do { \
        snap(A, B); num_x = X; printf("num %s %s %s %s", T, OP, X, Y); \
        nlog = 0; logging = 1; __typeof__(CALL) r_ = (CALL); logging = 0; num_nofree(); OUT(r_); \
    } while (0)
#define NUM3(OP, X, E, M, A, B, C, CALL) do { \
        snap3(A, B, C); num_x = X; printf("num n %s %s %s:%s", OP, X, E, M); \
        nlog = 0; logging = 1; lean_object *r_ = (CALL); logging = 0; num_nofree(); num_res(r_); \
    } while (0)
/* The self-test's mutation: lean_nat_big_mul(1, 2^64) returning its
   second operand, with one more reference, instead of a fresh result. */
static lean_object *share(lean_object *r, lean_object *b, const char *x, const char *y) {
#ifdef MUTATE_SHARE
    if (!strcmp(x, "1") && !strcmp(y, "18446744073709551616") && !lean_is_scalar(r)) {
        lean_dec(r); lean_inc(b); return b;
    }
#else
    (void)b; (void)x; (void)y;
#endif
    return r;
}
static lean_object *mknat(const char *s) { return lean_cstr_to_nat(s); }
static lean_object *mkint(const char *s) { return lean_cstr_to_int(s); }
static int is_big(lean_object *o) { return !lean_is_scalar(o); }
static lean_object *r_cstr;

static void nums(void) {
    lean_object *r;
    static const char *ns[] = {"0", "1", "5", "9223372036854775806", "9223372036854775807",
        "9223372036854775808", "18446744073709551615", "18446744073709551616",
        "340282366920938463463374607431768211456", "1267650600228229401496703205381"};
    const size_t nn = sizeof ns / sizeof ns[0];
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < nn; j++) {
        const char *x = ns[i], *y = ns[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "add", x, y, a, b, lean_nat_add(a, b), num_res);
        NUM("n", "sub", x, y, a, b, lean_nat_sub(a, b), num_res);
        NUM("n", "mul", x, y, a, b, lean_nat_mul(a, b), num_res);
        NUM("n", "div", x, y, a, b, lean_nat_div(a, b), num_res);
        NUM("n", "mod", x, y, a, b, lean_nat_mod(a, b), num_res);
        NUM("n", "eq", x, y, a, b, lean_nat_dec_eq(a, b), num_bool);
        NUM("n", "lt", x, y, a, b, lean_nat_dec_lt(a, b), num_bool);
        NUM("n", "le", x, y, a, b, lean_nat_dec_le(a, b), num_bool);
        if (is_big(a) || is_big(b)) {
            NUM("n", "badd", x, y, a, b, lean_nat_big_add(a, b), num_res);
            NUM("n", "bsub", x, y, a, b, lean_nat_big_sub(a, b), num_res);
            NUM("n", "bmul", x, y, a, b, share(lean_nat_big_mul(a, b), b, x, y), num_res);
            NUM("n", "bdiv", x, y, a, b, lean_nat_big_div(a, b), num_res);
            NUM("n", "bmod", x, y, a, b, lean_nat_big_mod(a, b), num_res);
            NUM("n", "beq", x, y, a, b, lean_nat_big_eq(a, b), num_bool);
            NUM("n", "blt", x, y, a, b, lean_nat_big_lt(a, b), num_bool);
            NUM("n", "ble", x, y, a, b, lean_nat_big_le(a, b), num_bool);
        }
        lean_dec(a); lean_dec(b);
    }
    static const uint64_t us[] = {0, 1, 0x7ffffffffffffffeULL, 0x7fffffffffffffffULL,
        0x8000000000000000ULL, 0x8000000000000001ULL, UINT64_MAX};
    for (size_t i = 0; i < sizeof us / sizeof us[0]; i++) {
        snap(NULL, NULL); printf("num n u64 %llu -", (unsigned long long)us[i]);
        nlog = 0; logging = 1; r = lean_uint64_to_nat(us[i]); logging = 0; num_res(r);
        snap(NULL, NULL); printf("num n usize %llu -", (unsigned long long)us[i]);
        nlog = 0; logging = 1; r = lean_usize_to_nat((size_t)us[i]); logging = 0; num_res(r);
    }
    static const char *is[] = {"0", "-1", "2147483647", "2147483648", "-2147483648", "-2147483649",
        "9223372036854775807", "-9223372036854775808", "-1267650600228229401496703205381",
        "1267650600228229401496703205381"};
    const size_t ni = sizeof is / sizeof is[0];
    for (size_t i = 0; i < ni; i++) for (size_t j = 0; j < ni; j++) {
        const char *x = is[i], *y = is[j];
        lean_object *a = mkint(x), *b = mkint(y);
        NUM("i", "add", x, y, a, b, lean_int_add(a, b), num_res);
        NUM("i", "sub", x, y, a, b, lean_int_sub(a, b), num_res);
        NUM("i", "mul", x, y, a, b, lean_int_mul(a, b), num_res);
        NUM("i", "div", x, y, a, b, lean_int_div(a, b), num_res);
        NUM("i", "mod", x, y, a, b, lean_int_mod(a, b), num_res);
        NUM("i", "ediv", x, y, a, b, lean_int_ediv(a, b), num_res);
        NUM("i", "emod", x, y, a, b, lean_int_emod(a, b), num_res);
        if (is_big(a) || is_big(b)) {
            NUM("i", "badd", x, y, a, b, lean_int_big_add(a, b), num_res);
            NUM("i", "bsub", x, y, a, b, lean_int_big_sub(a, b), num_res);
            NUM("i", "bmul", x, y, a, b, lean_int_big_mul(a, b), num_res);
            NUM("i", "bdiv", x, y, a, b, lean_int_big_div(a, b), num_res);
            NUM("i", "bmod", x, y, a, b, lean_int_big_mod(a, b), num_res);
            NUM("i", "bediv", x, y, a, b, lean_int_big_ediv(a, b), num_res);
            NUM("i", "bemod", x, y, a, b, lean_int_big_emod(a, b), num_res);
            NUM("i", "beq", x, y, a, b, lean_int_big_eq(a, b), num_bool);
            NUM("i", "blt", x, y, a, b, lean_int_big_lt(a, b), num_bool);
            NUM("i", "ble", x, y, a, b, lean_int_big_le(a, b), num_bool);
        }
        lean_dec(a); lean_dec(b);
    }
    static const int64_t s64[] = {0, -1, INT32_MAX, (int64_t)INT32_MAX + 1, INT32_MIN,
        (int64_t)INT32_MIN - 1, INT64_MAX, INT64_MIN};
    for (size_t i = 0; i < sizeof s64 / sizeof s64[0]; i++) {
        snap(NULL, NULL); printf("num i i64 %lld -", (long long)s64[i]);
        nlog = 0; logging = 1; r = lean_int64_to_int(s64[i]); logging = 0; num_res(r);
    }
    /* The temporary references the exports take to their borrowed big
       operands, at other counts: multi-threaded, persistent, stuck, at
       the domain's bounds (2^30 either side), and in the sticky-drop
       band (at LEAN_RC_STICKY_DROP and just above it), where an
       increment applies but its drop does not. Comparisons, a small
       difference, a quotient of 0, remainders that are the dividend
       (a smaller dividend, a zero divisor) and a fresh sum; the
       remainder last, as it keeps a reference. */
    static const int rcs[] = {-1, 0, LEAN_RC_STICKY, 1 << 30, -(1 << 30), LEAN_RC_STICKY_DROP,
        LEAN_RC_STICKY_DROP + 1};
    static const char *pairs[][2] = {{"18446744073709551616", "340282366920938463463374607431768211456"},
        {"340282366920938463463374607431768211456", "0"}, {"340282366920938463463374607431768211456", "5"}};
    for (size_t k = 0; k < sizeof rcs / sizeof rcs[0]; k++) {
        for (size_t i = 0; i < sizeof pairs / sizeof pairs[0]; i++) {
            const char *x = pairs[i][0], *y = pairs[i][1];
            lean_object *a = mknat(x), *b = mknat(y);
            if (is_big(a)) a->m_rc = rcs[k];
            if (is_big(b)) b->m_rc = rcs[k];
            NUM("n", "beq", x, y, a, b, lean_nat_big_eq(a, b), num_bool);
            NUM("n", "blt", x, y, a, b, lean_nat_big_lt(a, b), num_bool);
            NUM("n", "ble", x, y, a, b, lean_nat_big_le(a, b), num_bool);
            NUM("n", "bsub", x, y, a, b, lean_nat_big_sub(a, b), num_res);
            NUM("n", "badd", x, y, a, b, lean_nat_big_add(a, b), num_res);
            NUM("n", "bdiv", x, y, a, b, lean_nat_big_div(a, b), num_res);
            NUM("n", "bmod", x, y, a, b, lean_nat_big_mod(a, b), num_res);
            if (is_big(a)) a->m_rc = 1;
            if (is_big(b)) b->m_rc = 1;
            lean_dec(a); lean_dec(b);
        }
        const char *x = "18446744073709551616", *y = "-1267650600228229401496703205381";
        lean_object *a = mkint(x), *b = mkint(y);
        a->m_rc = rcs[k]; b->m_rc = rcs[k];
        NUM("i", "beq", x, y, a, b, lean_int_big_eq(a, b), num_bool);
        NUM("i", "blt", x, y, a, b, lean_int_big_lt(a, b), num_bool);
        NUM("i", "badd", x, y, a, b, lean_int_big_add(a, b), num_res);
        NUM("i", "bmod", x, y, a, b, lean_int_big_mod(a, b), num_res);
        a->m_rc = 1; b->m_rc = 1;
        lean_dec(a); lean_dec(b);
    }
}

/* The self-test's mutation: lean_nat_big_to_decimal changing a digit
   byte of its operand. */
static lean_object *corrupt(lean_object *r, lean_object *a) {
#ifdef MUTATE_OPERAND
    lean_sarray_cptr(a)[0] ^= 1;
#else
    (void)a;
#endif
    return r;
}

/* A string result: tADDR:BYTES:KIND, as num_res. */
static void num_str(lean_object *r) {
    /* read no further than the expected string: a string object whose
       m_size is the input's digits and the NUL, else no bytes */
    if (lean_is_scalar(r) || lean_ptr_tag(r) != LeanString || lean_string_size(r) != strlen(num_x) + 1) {
        printf(" t?"); num_ops(); return;
    }
    printf(" t%zx:", (size_t)r); hex(r, sizeof(lean_string_object) + lean_string_size(r));
    int k = -1;
    for (int i = 0; i < 2; i++) if (ops[i] && opaddr[i] == (uintptr_t)r) k = i;
    if (k < 0) printf(":new"); else printf(":a%d", k);
    num_ops();
}

/* Milestone 5's other big-number entry points: the inline functions on
   every pair (shifts and powers on bounded amounts and exponents, as
   larger ones panic or exhaust memory), the exports themselves where
   lean.h calls them (and on scalars, which they accept), the
   conversions from C strings, and to a decimal string. */
static void nums5(void) {
    static const char *ns[] = {"0", "1", "5", "9223372036854775806", "9223372036854775807",
        "9223372036854775808", "18446744073709551615", "18446744073709551616",
        "340282366920938463463374607431768211456", "1267650600228229401496703205381"};
    const size_t nn = sizeof ns / sizeof ns[0];
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < nn; j++) {
        const char *x = ns[i], *y = ns[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "land", x, y, a, b, lean_nat_land(a, b), num_res);
        NUM("n", "lor", x, y, a, b, lean_nat_lor(a, b), num_res);
        NUM("n", "lxor", x, y, a, b, lean_nat_lxor(a, b), num_res);
        NUM("n", "shiftr", x, y, a, b, lean_nat_shiftr(a, b), num_res);
        NUM("n", "gcd", x, y, a, b, lean_nat_gcd(a, b), num_res);
        /* both arguments the same object */
        if (i == j) NUM("n", "gcd", x, x, a, a, lean_nat_gcd(a, a), num_res);
        if (is_big(a) || is_big(b)) {
            NUM("n", "bland", x, y, a, b, lean_nat_big_land(a, b), num_res);
            NUM("n", "blor", x, y, a, b, lean_nat_big_lor(a, b), num_res);
            NUM("n", "bxor", x, y, a, b, lean_nat_big_xor(a, b), num_res);
            NUM("n", "bshiftr", x, y, a, b, lean_nat_big_shiftr(a, b), num_res);
        }
        lean_dec(a); lean_dec(b);
    }
    for (size_t i = 0; i < nn; i++) {
        const char *x = ns[i];
        lean_object *a = mknat(x);
        NUM("n", "succ", x, "-", a, NULL, lean_nat_succ(a), num_res);
        NUM("n", "bsucc", x, "-", a, NULL, lean_nat_big_succ(a), num_res);
        if (is_big(a)) NUM("n", "bdec", x, "-", a, NULL, corrupt(lean_nat_big_to_decimal(a), a), num_str);
        lean_dec(a);
    }
    /* a big gcd that neither operand holds: gcd(6 * 2^64, 10 * 2^64) = 2^65 */
    {
        const char *x = "110680464442257309696", *y = "184467440737095516160";
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "gcd", x, y, a, b, lean_nat_gcd(a, b), num_res);
        NUM("n", "gcd", y, x, b, a, lean_nat_gcd(b, a), num_res);
        lean_dec(a); lean_dec(b);
    }
    /* a shared gcd whose operands have one extent: gcd(2^64, 3 * 2^64) = 2^64 */
    {
        const char *x = "18446744073709551616", *y = "55340232221128654848";
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "gcd", x, y, a, b, lean_nat_gcd(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    /* the inline right shift's word path edge: shifts of 63, 64 and 65 */
    static const char *rs[] = {"63", "64", "65"};
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < 3; j++) {
        const char *x = ns[i], *y = rs[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "shiftr", x, y, a, b, lean_nat_shiftr(a, b), num_res);
        if (is_big(a)) NUM("n", "bshiftr", x, y, a, b, lean_nat_big_shiftr(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    /* decimal strings of 4000 digits (over 160 limbs: toDecimal's
       decimalPows/chunksRec path): 10^3999, 10^4000 - 1, and a mix with
       runs of zeros (which the chunks' padding must keep) */
    static char dd[3][4001];
    for (int k = 0; k < 4000; k++) {
        dd[0][k] = k ? '0' : '1';
        dd[1][k] = '9';
        dd[2][k] = k == 0 ? '7' : (k / 37) % 3 == 0 ? '0' : (char)('0' + (k * 31 + 7) % 10);
    }
    for (int i = 0; i < 3; i++) {
        dd[i][4000] = 0;
        lean_object *a = mknat(dd[i]);
        NUM("n", "bdec", dd[i], "-", a, NULL, corrupt(lean_nat_big_to_decimal(a), a), num_str);
        lean_dec(a);
    }
    /* shifts up to 130 bits, a zero shifted by more than UINT_MAX, and
       a shift of the word path's edge (2^62 << 1 overflows the small
       range) */
    static const char *sh[] = {"0", "1", "2", "5", "62", "63", "64", "65", "130"};
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < sizeof sh / sizeof sh[0]; j++) {
        const char *x = ns[i], *y = sh[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "shiftl", x, y, a, b, lean_nat_shiftl(a, b), num_res);
        NUM("n", "bshiftl", x, y, a, b, lean_nat_big_shiftl(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    static const char *zsh[] = {"4294967296", "18446744073709551616"};
    for (size_t j = 0; j < 2; j++) {
        lean_object *a = mknat("0"), *b = mknat(zsh[j]);
        NUM("n", "shiftl", "0", zsh[j], a, b, lean_nat_shiftl(a, b), num_res);
        NUM("n", "bshiftl", "0", zsh[j], a, b, lean_nat_big_shiftl(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    {
        lean_object *a = mknat("4611686018427387904"), *b = mknat("1");
        NUM("n", "shiftl", "4611686018427387904", "1", a, b, lean_nat_shiftl(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    /* powers: small exponents of every base, and exponents above
       UINT_MAX of 0 and 1 */
    static const char *ex[] = {"0", "1", "2", "3", "64"};
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < sizeof ex / sizeof ex[0]; j++) {
        const char *x = ns[i], *y = ex[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "pow", x, y, a, b, lean_nat_pow(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    static const char *hx[] = {"4294967296", "18446744073709551616", "1267650600228229401496703205381"};
    for (size_t i = 0; i < 2; i++) for (size_t j = 0; j < 3; j++) {
        const char *x = ns[i], *y = hx[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "pow", x, y, a, b, lean_nat_pow(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    static const char *is[] = {"0", "-1", "2147483647", "2147483648", "-2147483648", "-2147483649",
        "9223372036854775807", "-9223372036854775808", "-1267650600228229401496703205381",
        "1267650600228229401496703205381"};
    for (size_t i = 0; i < sizeof is / sizeof is[0]; i++) {
        const char *x = is[i];
        lean_object *a = mkint(x);
        NUM("i", "neg", x, "-", a, NULL, lean_int_neg(a), num_res);
        NUM("i", "bneg", x, "-", a, NULL, lean_int_big_neg(a), num_res);
        lean_dec(a);
    }
    /* the conversions from C strings: leading zeros, and an `Int`'s -0 */
    static const char *cn[] = {"0", "007", "9223372036854775807", "9223372036854775808",
        "000018446744073709551616", "1267650600228229401496703205381"};
    for (size_t i = 0; i < sizeof cn / sizeof cn[0]; i++) {
        snap(NULL, NULL); printf("num n cstr %s -", cn[i]);
        nlog = 0; logging = 1; r_cstr = lean_cstr_to_nat(cn[i]); logging = 0; num_res(r_cstr);
        lean_dec(r_cstr);
    }
    static const char *ci[] = {"0", "-0", "-007", "2147483647", "-2147483648", "-2147483649",
        "-1267650600228229401496703205381", "000018446744073709551616"};
    for (size_t i = 0; i < sizeof ci / sizeof ci[0]; i++) {
        snap(NULL, NULL); printf("num i cstr %s -", ci[i]);
        nlog = 0; logging = 1; r_cstr = lean_cstr_to_int(ci[i]); logging = 0; num_res(r_cstr);
        lean_dec(r_cstr);
    }
    /* long numerals, past the parser's 1024-digit split: the 4000-digit
       mix, unsigned and negated */
    static char ld[4002], keep[4002];
    ld[0] = '-'; memcpy(ld + 1, dd[2], 4001); memcpy(keep, ld, 4002);
    snap(NULL, NULL); printf("num n cstr %s -", dd[2]);
    nlog = 0; logging = 1; r_cstr = lean_cstr_to_nat(dd[2]); logging = 0; num_res(r_cstr);
    lean_dec(r_cstr);
    snap(NULL, NULL); printf("num i cstr %s -", ld);
    nlog = 0; logging = 1; r_cstr = lean_cstr_to_int(ld); logging = 0; num_res(r_cstr);
    lean_dec(r_cstr);
    /* the borrowed numerals unchanged, through their NULs */
    if (memcmp(ld, keep, 4002) || memcmp(dd[2], keep + 1, 4001)) {
        fprintf(stderr, "contracts: a conversion changed its C string\n"); exit(1);
    }
}

/* The self-test's mutation: lean_nat_big_hash's result with a bit
   flipped. */
static uint64_t flip_hash(uint64_t h) {
#ifdef MUTATE_HASH
    return h ^ 1;
#else
    return h;
#endif
}

/* The rest of milestone 5's borrowing entry points: lean_nat_overflow_mul
   on machine words, the exact divisions (on divisible and other pairs:
   the runtime does not use the divisibility), lean_nat_powmod, the
   queries and the conversions to `Int` from machine integers. */
static void nums6(void) {
    static const char *ns[] = {"0", "1", "5", "9223372036854775806", "9223372036854775807",
        "9223372036854775808", "18446744073709551615", "18446744073709551616",
        "340282366920938463463374607431768211456", "1267650600228229401496703205381",
        "55340232221128654848", "6", "12"};
    const size_t nn = sizeof ns / sizeof ns[0];
    static const uint64_t ws[] = {0, 1, 3, 0x100000000ULL, 0x4000000000000000ULL, 0x7fffffffffffffffULL,
        0x8000000000000000ULL, UINT64_MAX};
    const size_t nw = sizeof ws / sizeof ws[0];
    char bx[24], by[24];
    for (size_t i = 0; i < nw; i++) for (size_t j = 0; j < nw; j++) {
        snprintf(bx, sizeof bx, "%llu", (unsigned long long)ws[i]);
        snprintf(by, sizeof by, "%llu", (unsigned long long)ws[j]);
        NUM("n", "omul", bx, by, NULL, NULL, lean_nat_overflow_mul((size_t)ws[i], (size_t)ws[j]), num_res);
    }
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < nn; j++) {
        const char *x = ns[i], *y = ns[j];
        lean_object *a = mknat(x), *b = mknat(y);
        NUM("n", "divx", x, y, a, b, lean_nat_div_exact(a, b), num_res);
        if (is_big(a) || is_big(b)) NUM("n", "bdivx", x, y, a, b, lean_nat_big_div_exact(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    for (size_t i = 0; i < nn; i++) {
        const char *x = ns[i];
        lean_object *a = mknat(x);
        NUM("n", "log2", x, "-", a, NULL, lean_nat_log2(a), num_res);
        NUM("n", "tz", x, "-", a, NULL, lean_nat_trailing_zeros(a), num_res);
        NUM("n", "size", x, "-", a, NULL, (uint64_t)lean_nat_size_in_bytes(a), num_word);
        NUM("n", "hash", x, "-", a, NULL, lean_nat_hash(a), num_word);
        if (is_big(a)) NUM("n", "bhash", x, "-", a, NULL, flip_hash(lean_nat_big_hash(a)), num_word);
        lean_dec(a);
    }
    /* a big hash of many digits, whose top digit has zero bytes */
    {
        static char d[1001];
        for (int k = 0; k < 1000; k++) d[k] = (char)('0' + (k * 7 + 3) % 10);
        d[1000] = 0;
        lean_object *a = mknat(d);
        NUM("n", "bhash", d, "-", a, NULL, flip_hash(lean_nat_big_hash(a)), num_word);
        NUM("n", "log2", d, "-", a, NULL, lean_nat_log2(a), num_res);
        NUM("n", "size", d, "-", a, NULL, (uint64_t)lean_nat_size_in_bytes(a), num_word);
        lean_dec(a);
    }
    /* modular powers: a modulus of 0 is lean_nat_pow's, of 1 a box of 0 */
    static const char *pb[] = {"0", "1", "2", "5", "18446744073709551615", "18446744073709551616",
        "1267650600228229401496703205381"};
    static const char *pe[] = {"0", "1", "2", "3", "64", "18446744073709551616"};
    static const char *pm[] = {"0", "1", "7", "18446744073709551616", "1267650600228229401496703205381"};
    for (size_t i = 0; i < sizeof pb / sizeof pb[0]; i++)
    for (size_t j = 0; j < sizeof pe / sizeof pe[0]; j++)
    for (size_t k = 0; k < sizeof pm / sizeof pm[0]; k++) {
        /* lean_nat_pow panics on a base above 1 and an exponent above UINT_MAX */
        if (k == 0 && j == 5 && i > 1) continue;
        lean_object *a = mknat(pb[i]), *b = mknat(pe[j]), *c = mknat(pm[k]);
        NUM3("powmod", pb[i], pe[j], pm[k], a, b, c, lean_nat_powmod(a, b, c));
        lean_dec(a); lean_dec(b); lean_dec(c);
    }
    static const char *is[] = {"0", "-1", "6", "-6", "-12", "2147483647", "2147483648", "-2147483648",
        "-2147483649", "9223372036854775807", "-9223372036854775808", "-1267650600228229401496703205381",
        "1267650600228229401496703205381", "-55340232221128654848"};
    const size_t ni = sizeof is / sizeof is[0];
    for (size_t i = 0; i < ni; i++) for (size_t j = 0; j < ni; j++) {
        const char *x = is[i], *y = is[j];
        lean_object *a = mkint(x), *b = mkint(y);
        NUM("i", "divx", x, y, a, b, lean_int_div_exact(a, b), num_res);
        if (is_big(a) || is_big(b)) NUM("i", "bdivx", x, y, a, b, lean_int_big_div_exact(a, b), num_res);
        lean_dec(a); lean_dec(b);
    }
    for (size_t i = 0; i < ni; i++) {
        const char *x = is[i];
        lean_object *a = mkint(x);
        NUM("i", "tz", x, "-", a, NULL, lean_int_trailing_zeros(a), num_res);
        NUM("i", "nonneg", x, "-", a, NULL, lean_int_dec_nonneg(a), num_bool);
        NUM("i", "bnonneg", x, "-", a, NULL, lean_int_big_nonneg(a), num_bool);
        lean_dec(a);
    }
    for (size_t i = 0; i < nw; i++) {
        snprintf(bx, sizeof bx, "%llu", (unsigned long long)ws[i]);
        NUM("i", "btoint", bx, "-", NULL, NULL, lean_big_size_t_to_int((size_t)ws[i]), num_res);
    }
    static const int i32[] = {0, -1, 1, INT_MAX, INT_MIN};
    for (size_t i = 0; i < sizeof i32 / sizeof i32[0]; i++) {
        snprintf(bx, sizeof bx, "%d", i32[i]);
        NUM("i", "bint", bx, "-", NULL, NULL, lean_big_int_to_int(i32[i]), num_res);
        NUM("i", "inttoint", bx, "-", NULL, NULL, lean_int_to_int(i32[i]), num_res);
    }
}

/* The owned conversions: `own OP X RC RES AFTER FREES`, the operand built
   from X (decimal; for dec the string's bytes in hex, - for none) and its
   count set to RC (- for a tagged scalar); RES as num_res, KIND a0 only
   for the operand itself when it survives, or for dec s1 or
   cADDR:BYTES:FIELD, BYTES the constructor's 16 bytes and FIELD its field
   as num_res prints a result; AFTER the operand's count after the call,
   F if it was freed, - for a scalar; FREES the number of frees. */
static void own_res(lean_object *r, uintptr_t ain, int live) {
    if (lean_is_scalar(r)) { printf(" s%zx", (size_t)r); return; }
    printf(" m%zx:", (size_t)r); hex(r, sizeof(lean_sarray_object) + lean_sarray_size(r));
    printf(live && (uintptr_t)r == ain ? ":a0" : ":new");
}
/* An owned operand's bytes after m_rc through its extent, saved before
   the call: one that survives keeps them (a drop writes only m_rc, a
   result that is the operand changes nothing). */
static unsigned char ownbytes[MAXOP * 2];
static size_t ownlen;
static void own_snap(lean_object *o) {
    ownlen = lean_object_byte_size(o) - 4;
    if (ownlen > sizeof ownbytes) { fprintf(stderr, "contracts: an owned operand too large to snapshot\n"); exit(1); }
    memcpy(ownbytes, (unsigned char *)o + 4, ownlen);
}
static void own_after(lean_object *o, uintptr_t ain) {
    if (!ain) printf(" -");
    else if (was_freed(ain)) printf(" F");
    else {
        if (memcmp(ownbytes, (unsigned char *)o + 4, ownlen)) {
            fprintf(stderr, "contracts: an owned call changed its surviving operand\n");
            fflush(stdout);
            exit(1);
        }
        printf(" %d", o->m_rc);
    }
    printf(" %d\n", nlog);
}
#define OWN(OP, X, RC, A, CALL) do { \
        lean_object *o_ = (A); uintptr_t ain_ = lean_is_scalar(o_) ? 0 : (uintptr_t)o_; \
        if (ain_) { o_->m_rc = (RC); own_snap(o_); } \
        printf("own %s %s ", OP, X); if (ain_) printf("%d", (RC)); else printf("-"); \
        nlog = 0; logging = 1; lean_object *r_ = (CALL); logging = 0; \
        own_res(r_, ain_, ain_ && !was_freed(ain_)); own_after(o_, ain_); \
        if (ain_ && !was_freed(ain_) && (uintptr_t)r_ != ain_) { o_->m_rc = 1; lean_dec(o_); } \
        lean_dec(r_); \
    } while (0)
/* The self-test's mutation: lean_decode_decimal_lit's value one more. */
static lean_object *bump(lean_object *r) {
#ifdef MUTATE_DECODE
    if (!lean_is_scalar(r) && lean_is_scalar(lean_ctor_get(r, 0)))
        lean_ctor_set(r, 0, lean_box(lean_unbox(lean_ctor_get(r, 0)) + 1));
#endif
    return r;
}
static void own_dec(const char *s, int rc) {
    lean_object *o = lean_mk_string(s);
    uintptr_t ain = (uintptr_t)o;
    o->m_rc = rc;
    own_snap(o);
    printf("own dec ");
    if (!*s) printf("-"); else hex(s, strlen(s));
    printf(" %d", rc);
    nlog = 0; logging = 1; lean_object *r = bump(lean_decode_decimal_lit(o)); logging = 0;
#ifdef MUTATE_OWNBYTE
    if (!was_freed(ain)) ((unsigned char *)lean_string_cstr(o))[0] ^= 1;
#endif
    if (lean_is_scalar(r)) printf(" s%zx", (size_t)r);
    else {
        printf(" c%zx:", (size_t)r); hex(r, 16); printf(":");
        lean_object *f = lean_ctor_get(r, 0);
        if (lean_is_scalar(f)) printf("s%zx", (size_t)f);
        else {
            printf("m%zx:", (size_t)f); hex(f, sizeof(lean_sarray_object) + lean_sarray_size(f));
            printf(":new");
        }
    }
    own_after(o, ain);
    if (!was_freed(ain)) { o->m_rc = 1; lean_dec(o); }
    lean_dec(r);
}
static void owned(void) {
    /* lean_nat_to_int: tagged scalars (boxed, or above LEAN_MAX_SMALL_INT
       a fresh Int) and big Nats (themselves) */
    static const char *nt[] = {"0", "5", "2147483647", "2147483648", "9223372036854775807",
        "9223372036854775808", "1267650600228229401496703205381"};
    for (size_t i = 0; i < sizeof nt / sizeof nt[0]; i++) {
        OWN("toint", nt[i], 1, mknat(nt[i]), lean_nat_to_int(o_));
    }
    /* lean_int_to_nat and lean_big_int_to_nat on non-negative Ints, at
       counts that free the operand, keep it (2), and leave it
       (persistent, multi-threaded) */
    static const char *it[] = {"0", "5", "2147483647", "2147483648", "9223372036854775807",
        "9223372036854775808", "18446744073709551615", "18446744073709551616",
        "1267650600228229401496703205381"};
    static const int rcs[] = {1, 2, 0, -1, -2};
    for (size_t i = 0; i < sizeof it / sizeof it[0]; i++)
    for (size_t k = 0; k < sizeof rcs / sizeof rcs[0]; k++) {
        lean_object *t = mkint(it[i]);
        int big = is_big(t);
        lean_dec(t);
        if (!big && k > 0) continue;
        OWN("tonat", it[i], rcs[k], mkint(it[i]), lean_int_to_nat(o_));
        if (big) OWN("btonat", it[i], rcs[k], mkint(it[i]), lean_big_int_to_nat(o_));
    }
    /* lean_decode_decimal_lit: underscores anywhere, other bytes, the
       19-digit edge (Big.ofUInt64 above LEAN_MAX_SMALL_NAT), more digits
       (collected, then Big.ofDigitsDC, boxed when small), at counts that
       free the string and keep it */
    static char longd[4001];
    for (int k = 0; k < 4000; k++) longd[k] = (char)('0' + (k * 31 + 7) % 10);
    longd[4000] = 0;
    const char *ds[] = {"", "_", "0", "007", "1_000", "_1__2_", "12a", "1 2", "-1", "\xd9\xa1",
        "9223372036854775807", "9223372036854775808", "9999999999999999999", "18446744073709551615",
        "18446744073709551616", "00000000000000000000005", "1_8446744073709551616", longd};
    for (size_t i = 0; i < sizeof ds / sizeof ds[0]; i++) {
        own_dec(ds[i], 1);
        own_dec(ds[i], 2);
    }
}

/* Closure code for the apply fixtures: each logs its name, the number
   of frees logged so far (which tells a release before the call from
   one after) and its arguments. */
static lean_object *apfix[4];
static char aplog[4096];
static void aparg(lean_object *a) {
    size_t l = strlen(aplog);
    for (int i = 1; i < 4; i++)
        if (apfix[i] == a) { snprintf(aplog + l, sizeof aplog - l, ".n%d", i); return; }
    if (lean_is_scalar(a)) snprintf(aplog + l, sizeof aplog - l, ".s%zx", (size_t)a);
    else snprintf(aplog + l, sizeof aplog - l, ".?");
}
static void apcall(const char *name) {
    size_t l = strlen(aplog);
    snprintf(aplog + l, sizeof aplog - l, "%s%s@%d:", l ? "," : "", name, nlog);
}
static lean_object *rec1(lean_object *a) { apcall("rec1"); aparg(a); return lean_box(0x77); }
static lean_object *rec2(lean_object *a, lean_object *b) {
    apcall("rec2"); aparg(a); aparg(b); return lean_box(0x77);
}
static lean_object *rec3(lean_object *a, lean_object *b, lean_object *c) {
    apcall("rec3"); aparg(a); aparg(b); aparg(c); return lean_box(0x77);
}
/* The closure ov2 and ovm return: its address and the number of frees
   logged when it was allocated, so that its free is told from a second
   free of an input at the same address. */
static uintptr_t apnew;
static int apnew_at;
static unsigned char apnew_bytes[20];
static lean_object *apfresh(void) {
    lean_object *c = lean_alloc_closure((void *)rec1, 1, 0);
    apnew = (uintptr_t)c; apnew_at = nlog;
    /* its bytes after m_rc, for the thunk fixtures' check of the cached closure */
    memcpy(apnew_bytes, (unsigned char *)c + 4, sizeof apnew_bytes);
    return c;
}
static lean_object *ov2(lean_object *a, lean_object *b) {
    apcall("ov2"); aparg(a); aparg(b); return apfresh();
}
/* Codes of arity above 16 take their arguments as an array (FNN). */
static lean_object *recm(lean_object **as) {
    apcall("recm"); for (int i = 0; i < 18; i++) aparg(as[i]); return lean_box(0x77);
}
static lean_object *ovm(lean_object **as) {
    apcall("ovm"); for (int i = 0; i < 17; i++) aparg(as[i]);
    return apfresh();
}
static const char *codename(void *f) {
    return f == (void *)rec1 ? "rec1" : f == (void *)rec2 ? "rec2" : f == (void *)rec3 ? "rec3"
        : f == (void *)ov2 ? "ov2" : f == (void *)recm ? "recm" : f == (void *)ovm ? "ovm" : "?";
}

/* The frees of an application, labelled by allocation lifetime: r for
   the closure a code returned (allocated before the free, not freed
   yet), I for input object I while it is live, ? for anything else (a
   second free of an input, or a block not allocated in view). */
static void apfrees(const uintptr_t *addrs, int n) {
    if (nlog == 0) { printf(" -"); return; }
    int freed[8] = {0}, newfreed = 0;
    for (int i = 0; i < nlog; i++) {
        printf("%s", i ? "," : " ");
        int k = -1;
#ifdef MUTATE_NOGUARD
        if (apnew && logp[i] == apnew && !newfreed) { newfreed = 1; printf("r"); }
#else
        if (apnew && logp[i] == apnew && apnew_at <= i && !newfreed) { newfreed = 1; printf("r"); }
#endif
        else {
            for (int j = 0; j < n; j++) if (addrs[j] == logp[i] && !freed[j]) k = j;
            if (k < 0) printf("?"); else { freed[k] = 1; printf("%d", k); }
        }
        if (logsz[i] < 0) printf(".-"); else printf(".%llx", logsz[i]);
    }
}

/* apfrees on synthetic logs: two frees of one address X, with the
   returned closure recorded at X between them (reuse: 0 then r), at
   another address (a second free of the input: 0 then ?), and at X but
   allocated after both frees (0 then ?). */
static void apfrees_selftest(void) {
    static const struct { const char *name; int same, at; } ts[] = {
        {"reuse", 1, 1}, {"other", 0, 1}, {"late", 1, 2}};
    uintptr_t x = 0x1000, addrs[4] = {x, 0, 0, 0};
    for (size_t t = 0; t < sizeof ts / sizeof ts[0]; t++) {
        nlog = 2; logp[0] = logp[1] = x; logsz[0] = logsz[1] = 0x18;
        apnew = ts[t].same ? x : 0x2000; apnew_at = ts[t].at;
        printf("apfreetest %s", ts[t].name); apfrees(addrs, 4); printf("\n");
    }
    nlog = 0; apnew = 0;
}

/* One application: through lean_apply_1/2/3 (via 'k') or lean_apply_n
   (via 'n', lean_apply_m above 16 arguments), of a closure of `code`
   (named by the table, not read back) or, for code "-", of the tagged
   scalar lean_box(0) to a fresh string (node 1) and boxes. */
static void apply1case(char via, const char *name, void *code, unsigned ar, unsigned nf, unsigned n,
                       int rc) {
    lean_object *f;
    lean_object *as[18];
    apfix[1] = apfix[2] = apfix[3] = NULL;
    for (unsigned i = 0; i < 18; i++) as[i] = lean_box(0x100 + i);
    if (code) {
        f = lean_alloc_closure(code, ar, nf);
        for (unsigned j = 0; j < nf; j++) {
            apfix[j + 1] = lean_mk_string("x");
            lean_closure_set(f, j, apfix[j + 1]);
        }
        if (rc == 2) lean_inc_ref(f);
    } else {
        f = lean_box(0);
        apfix[1] = mk('t', 0, 3);
        as[0] = apfix[1];
    }
    uintptr_t addrs[4] = {(uintptr_t)f, (uintptr_t)apfix[1], (uintptr_t)apfix[2], (uintptr_t)apfix[3]};
    aplog[0] = 0;
    apnew = 0; apnew_at = 0;
    nlog = 0; logging = 1;
    lean_object *r = via == 'n' ? lean_apply_n(f, n, as)
        : n == 1 ? lean_apply_1(f, as[0]) : n == 2 ? lean_apply_2(f, as[0], as[1])
        : lean_apply_3(f, as[0], as[1], as[2]);
    logging = 0;
    printf("apply %c %s %x %x %d %x %s", via, name, ar, nf, rc, n, aplog[0] ? aplog : "-");
    apfrees(addrs, 4);
    if (nf == 0) printf(" -");
    for (unsigned j = 0; j < nf; j++) printf("%s%u.%d", j ? "," : " ", j + 1, apfix[j + 1]->m_rc);
    if (!code) printf(" -");
    else if (was_freed(addrs[0])) printf(" F");
    else printf(" %d", f->m_rc);
    if (lean_is_scalar(r)) printf(" s%zx\n", (size_t)r);
    else {
        aplog[0] = 0;
        for (unsigned j = 0; j < lean_closure_num_fixed(r); j++) aparg(lean_closure_get(r, j));
        printf(" c%s.%x.%x.%d%s\n", codename(lean_closure_fun(r)), lean_closure_arity(r),
            r->m_cs_sz, r->m_rc, aplog);
    }
}

/* The thunk fixtures' codes: each records the thunk's slots at entry
   (thslots), then returns lean_box(0x77) (thr) or a fresh closure (thc,
   as ov2 does). */
static lean_object *thobs;
static uintptr_t thaddr, thcloaddr;
static int thshared;
static char thslots[64];
/* the thunk's whole header (m_rc included) before forcing, which the
   code must see unchanged */
static unsigned char thhdr[8];
static void thsee(void) {
    if (was_freed(thaddr)) { fprintf(stderr, "contracts: forcing freed its thunk\n"); exit(1); }
    char hdr = memcmp(thhdr, (unsigned char *)thobs, 8) ? '!' : 'h';
    /* and a shared closure's count, which its release has dropped (an
       exclusive one is freed, which the free log shows; a shared one
       freed is recorded F, before any read of it) */
    if (thshared && was_freed(thcloaddr))
        snprintf(thslots, sizeof thslots, "%zx.%zx.F.%c", (size_t)lean_to_thunk(thobs)->m_value,
            (size_t)lean_to_thunk(thobs)->m_closure, hdr);
    else if (thshared) snprintf(thslots, sizeof thslots, "%zx.%zx.%d.%c", (size_t)lean_to_thunk(thobs)->m_value,
        (size_t)lean_to_thunk(thobs)->m_closure, ((lean_object *)thcloaddr)->m_rc, hdr);
    else snprintf(thslots, sizeof thslots, "%zx.%zx.-.%c", (size_t)lean_to_thunk(thobs)->m_value,
        (size_t)lean_to_thunk(thobs)->m_closure, hdr);
}
static lean_object *thr(lean_object *a) { apcall("thr"); aparg(a); thsee(); return lean_box(0x77); }
static lean_object *thc(lean_object *a) { apcall("thc"); aparg(a); thsee(); return apfresh(); }

/* lean_thunk_get (VIA 'g') or lean_thunk_get_own ('o') of an unforced
   thunk of count trc, of a closure of `code` with count crc. */
static void thunk1(char via, const char *name, void *code, int trc, int crc) {
    lean_object *c = lean_alloc_closure(code, 1, 0);
    if (crc == 2) lean_inc_ref(c);
    /* the closure's bytes after m_rc, which a surviving closure keeps */
    unsigned char cb[20];
    memcpy(cb, (unsigned char *)c + 4, sizeof cb);
    lean_object *t = lean_mk_thunk(c);
    if (trc == 2) lean_inc_ref(t);
    /* trc 0: a stuck single-threaded count (never freed; leaked) */
    if (trc == 0) t->m_rc = LEAN_RC_STUCK_ST;
    uintptr_t addrs[4] = {(uintptr_t)c, (uintptr_t)t, 0, 0};
    apfix[1] = apfix[2] = apfix[3] = NULL;
    thobs = t; thaddr = (uintptr_t)t; thcloaddr = (uintptr_t)c; thshared = crc == 2; strcpy(thslots, "-");
    memcpy(thhdr, (unsigned char *)t, 8);
    /* the thunk's header bytes after m_rc, which forcing keeps */
    unsigned char th[4];
    memcpy(th, (unsigned char *)t + 4, 4);
    aplog[0] = 0; apnew = 0; apnew_at = 0;
    nlog = 0; logging = 1;
    lean_object *r = via == 'o' ? lean_thunk_get_own(t) : lean_thunk_get(t);
    logging = 0;
#ifdef MUTATE_THUNKHDR
    /* the self-test's mutation: forcing changing the thunk's m_other */
    ((unsigned char *)t)[6] ^= 1;
#endif
    /* a freed thunk or value: fail at once, before reading it */
    if (was_freed(addrs[1])) { fprintf(stderr, "contracts: forcing freed its thunk\n"); exit(1); }
    printf("thunk %c %s %d %d %s", via, name, trc == 0 ? LEAN_RC_STUCK_ST : trc, crc, aplog[0] ? aplog : "-");
    apfrees(addrs, 4);
    lean_object *v = lean_to_thunk(t)->m_value;
    /* (the returned closure may reuse the released closure's block:
       only a free logged after its allocation is one of it) */
    if (!lean_is_scalar(v)) {
        int freed = 0;
        for (int i = (uintptr_t)v == apnew ? apnew_at : 0; i < nlog; i++)
            if (logp[i] == (uintptr_t)v) freed = 1;
        if (freed) { fprintf(stderr, "contracts: forcing freed its value\n"); exit(1); }
    }
    if (lean_is_scalar(v)) printf(" s%zx", (size_t)v);
    else if ((uintptr_t)v == apnew && memcmp(apnew_bytes, (unsigned char *)v + 4, sizeof apnew_bytes)) {
        /* the cached closure's layout changed: stop before sizing it */
        fprintf(stderr, "contracts: forcing changed its value's bytes\n"); exit(1);
    }
    else if ((uintptr_t)v == apnew)
        printf(" r:%s.%x.%x", codename(lean_closure_fun(v)), lean_closure_arity(v), lean_closure_num_fixed(v));
    else {
        /* neither a scalar nor the code's live result (a missing
           publication leaves null): fail before reading it */
        fprintf(stderr, "contracts: forcing left m_value %p, not the code's result\n", (void *)v); exit(1);
    }
    printf(" %zx %d %d", (size_t)lean_to_thunk(t)->m_closure,
        r == v && !memcmp(th, (unsigned char *)t + 4, 4), t->m_rc);
    if (was_freed(addrs[0])) printf(" F");
    else if (memcmp(cb, (unsigned char *)c + 4, sizeof cb)) printf(" ?");
    else printf(" %d", c->m_rc);
    if (lean_is_scalar(v)) printf(" -"); else printf(" %d", v->m_rc);
    /* a heap value's bytes after m_rc, which the second get keeps */
    unsigned char vb2[64];
    size_t vn2 = lean_is_scalar(v) ? 0 : lean_object_byte_size(v) - 4;
    if (vn2 > sizeof vb2) { fprintf(stderr, "contracts: a thunk value too large\n"); exit(1); }
    if (vn2) memcpy(vb2, (unsigned char *)v + 4, vn2);
    int crc0 = was_freed(addrs[0]) ? 0 : c->m_rc;
    /* the counts cleanup relies on: the value's the call's reference
       (one more after lean_thunk_get_own), the closure's dropped */
    int vrc1 = lean_is_scalar(v) ? 0 : v->m_rc;
    int clean = (lean_is_scalar(v) || vrc1 == (via == 'o' ? 2 : 1)) &&
        (crc == 2 ? crc0 == 1 : crc0 == 0) && (trc == 0 || t->m_rc == trc) && r == v;
    aplog[0] = 0; nlog = 0; logging = 1;
    int trc0 = t->m_rc;
    lean_object *r2 = lean_thunk_get(t);
    logging = 0;
    if (nlog) { fprintf(stderr, "contracts: a forced thunk's get freed\n"); exit(1); }
    int kept = lean_to_thunk(t)->m_value == v && lean_to_thunk(t)->m_closure == NULL &&
        !memcmp(th, (unsigned char *)t + 4, 4) && (!vn2 || !memcmp(vb2, (unsigned char *)v + 4, vn2)) &&
        (!crc0 || (c->m_rc == crc0 && !memcmp(cb, (unsigned char *)c + 4, sizeof cb)));
    printf(" %s.%d.%d.%d.%d.", aplog[0] ? aplog : "-", nlog, r2 == r, kept, t->m_rc);
    if (lean_is_scalar(v)) printf("-"); else printf("%d", v->m_rc);
    printf(" %s", thslots);
    /* a cache the second get changed: stop (and leak) before another
       read, which could wait forever on an emptied m_value */
    if (!kept || r2 != r) { printf(" ?\n"); return; }
    /* an owned read of the forced thunk (lean_thunk_get_own's cached
       path): the value's count after it, then the reference dropped */
    aplog[0] = 0; nlog = 0; logging = 1;
    lean_object *r3 = lean_thunk_get_own(t);
    logging = 0;
    if (aplog[0]) { fprintf(stderr, "contracts: an owned cached read called the code\n"); exit(1); }
    if (nlog) { fprintf(stderr, "contracts: an owned cached read freed\n"); exit(1); }
    /* the cached path changes only the value's count */
    int kept3 = lean_to_thunk(t)->m_value == v && lean_to_thunk(t)->m_closure == NULL &&
        !memcmp(th, (unsigned char *)t + 4, 4) && (!vn2 || !memcmp(vb2, (unsigned char *)v + 4, vn2)) &&
        (!crc0 || (c->m_rc == crc0 && !memcmp(cb, (unsigned char *)c + 4, sizeof cb)));
    if (r3 != v || !kept3 || t->m_rc != trc0) { printf(" ?\n"); clean = 0; }
    else if (lean_is_scalar(v)) printf(" -\n"); else printf(" %d\n", v->m_rc);
    if (!lean_is_scalar(v) && v->m_rc != vrc1 + 1) clean = 0;
    /* a record the checker will reject: leak rather than drop references
       whose counts are wrong (a drop could free the value or the thunk
       and touch freed storage before the checker reports) */
    if (!clean) return;
    lean_dec(r3);
    if (via == 'o') lean_dec(r);
    if (crc == 2) lean_dec(c);
    if (trc == 2) lean_dec(t);
    lean_dec(t);
}

lean_object *lean_io_wait(lean_object *t);

/* lean_io_wait of a completed task, whose value is lean_box(7) (kind
   's') or a fresh string with one more reference when vrc is 2 ('t'):
   single-threaded at count trc, or (mt) marked multi-threaded by
   lean_mark_mt, which marks its value too, and then incremented trc
   times. The tasks are not freed (their deletion is outside the
   contracts). */
static void iowait1(char kind, int trc, int vrc, int mt) {
    lean_object *v = kind == 's' ? lean_box(7) : lean_mk_string("v");
    if (kind == 't' && vrc == 2) lean_inc_ref(v);
    lean_object *t = lean_task_pure(v);
    if (mt) { lean_mark_mt(t); for (int i = 0; i < trc; i++) lean_inc_ref(t); }
    else t->m_rc = trc;
    uintptr_t addrs[2] = {(uintptr_t)t, (uintptr_t)v};
    /* a string value's bytes after m_rc, which the wait keeps */
    unsigned char vb[64];
    size_t vn = kind == 't' ? lean_object_byte_size(v) - 4 : 0;
    if (vn > sizeof vb) { fprintf(stderr, "contracts: a task value too large\n"); exit(1); }
    if (vn) memcpy(vb, (unsigned char *)v + 4, vn);
    unsigned char tb[4];
    memcpy(tb, (unsigned char *)t + 4, 4);
    printf("iowait %c %d ", kind, t->m_rc);
    if (kind == 's') printf("-"); else printf("%d", v->m_rc);
    nlog = 0; logging = 1;
    lean_object *r = lean_io_wait(t);
    logging = 0;
    /* a freed task or value: fail at once, before reading it */
    if (was_freed(addrs[0]) || (vn && was_freed(addrs[1]))) {
        fprintf(stderr, "contracts: lean_io_wait freed its task or value\n"); exit(1);
    }
#ifdef MUTATE_TASKVALUE
    /* the self-test's mutation: the wait changing its string's byte */
    if (vn) ((char *)lean_string_cstr(v))[0] ^= 1;
#endif
    printf(" %s %d ", r == v ? "same" : "other", t->m_rc);
    if (kind == 's') printf("-"); else printf("%d", v->m_rc);
    frees(addrs, 2);
    /* the task stays completed: its value and a null m_imp */
    printf(" %d\n", lean_to_task(t)->m_value == v && lean_to_task(t)->m_imp == NULL &&
        (!vn || !memcmp(vb, (unsigned char *)v + 4, vn)) && !memcmp(tb, (unsigned char *)t + 4, 4));
}

/* Cached reads of a forced thunk marked multi-threaded (lean_mark_mt
   marks its value, a fresh string, too): a borrowed read, then an owned
   one. Record: thunkmt TRC VRC SAME KEPT FREES SAME' VRC' KEPT' FREES',
   KEPT the slots, the header bytes, the thunk's count and the value's
   bytes after m_rc (and, for the borrowed read, its count). */
static void thunkmt1(void) {
    lean_object *v = lean_mk_string("v");
    lean_object *t = lean_thunk_pure(v);
    lean_mark_mt(t);
    uintptr_t addrs[2] = {(uintptr_t)t, (uintptr_t)v};
    unsigned char th[8], vb[64];
    size_t vn = lean_object_byte_size(v) - 4;
    if (vn > sizeof vb) { fprintf(stderr, "contracts: a thunk value too large\n"); exit(1); }
    memcpy(th, (unsigned char *)t, 8); memcpy(vb, (unsigned char *)v + 4, vn);
    int vrc = v->m_rc;
    printf("thunkmt %d %d", t->m_rc, vrc);
    nlog = 0; logging = 1;
    lean_object *r = lean_thunk_get(t);
    logging = 0;
    if (was_freed(addrs[0]) || was_freed(addrs[1])) { fprintf(stderr, "contracts: a cached read freed\n"); exit(1); }
    int kept = lean_to_thunk(t)->m_value == v && lean_to_thunk(t)->m_closure == NULL &&
        !memcmp(th, (unsigned char *)t, 8) && !memcmp(vb, (unsigned char *)v + 4, vn);
    printf(" %d %d", r == v, kept && v->m_rc == vrc);
    frees(addrs, 2);
    /* a cache the borrowed read changed: stop (and leak) before the
       owned read, which could wait forever on an emptied m_value */
    if (r != v || !kept) { printf(" 0 ? 0 -\n"); return; }
    nlog = 0; logging = 1;
    lean_object *r2 = lean_thunk_get_own(t);
    logging = 0;
    if (was_freed(addrs[0]) || was_freed(addrs[1])) { fprintf(stderr, "contracts: a cached read freed\n"); exit(1); }
    int kept2 = lean_to_thunk(t)->m_value == v && lean_to_thunk(t)->m_closure == NULL &&
        !memcmp(th, (unsigned char *)t, 8) && !memcmp(vb, (unsigned char *)v + 4, vn);
    printf(" %d %d %d", r2 == v, v->m_rc, kept2);
    frees(addrs, 2);
    printf("\n");
    /* (leaked: an MT object's drop is outside these fixtures) */
}

static void thunks(void) {
    thunkmt1();
    static const struct { const char *name; void *code; } cs[] = {
        {"thr", (void *)thr}, {"thc", (void *)thc}};
    for (size_t i = 0; i < 2; i++) for (int trc = 0; trc <= 2; trc++) for (int crc = 1; crc <= 2; crc++) {
        thunk1('g', cs[i].name, cs[i].code, trc, crc);
        thunk1('o', cs[i].name, cs[i].code, trc, crc);
    }
    static const struct { int trc, mt; } ts[] = {{2, 0}, {3, 0}, {1, 1}, {2, 1}};
    for (size_t i = 0; i < 4; i++) {
        iowait1('s', ts[i].trc, 0, ts[i].mt);
        iowait1('t', ts[i].trc, 1, ts[i].mt);
        iowait1('t', ts[i].trc, 2, ts[i].mt);
    }
}

static void applies(void) {
    static const struct { const char *name; void *code; unsigned ar, nf, n; } cs[] = {
        {"rec1", (void *)rec1, 1, 0, 1}, {"rec2", (void *)rec2, 2, 1, 1}, {"rec3", (void *)rec3, 3, 2, 1},
        {"rec3", (void *)rec3, 3, 1, 1}, {"rec3", (void *)rec3, 3, 0, 1}, {"rec2", (void *)rec2, 2, 0, 2},
        {"rec3", (void *)rec3, 3, 1, 2}, {"rec3", (void *)rec3, 3, 0, 2}, {"rec3", (void *)rec3, 3, 0, 3},
        {"ov2", (void *)ov2, 2, 0, 3}, {"ov2", (void *)ov2, 2, 1, 2}};
    for (size_t i = 0; i < sizeof cs / sizeof cs[0]; i++) for (int rc = 1; rc <= 2; rc++) {
        apply1case('k', cs[i].name, cs[i].code, cs[i].ar, cs[i].nf, cs[i].n, rc);
        apply1case('n', cs[i].name, cs[i].code, cs[i].ar, cs[i].nf, cs[i].n, rc);
    }
    /* Through lean_apply_n only: lean_apply_16's apply_oversat, and
       lean_apply_m (exact, under-applied, and over-applied, of a code of
       arity at most 16 and of one above). */
    static const struct { const char *name; void *code; unsigned ar, nf, n; } ms[] = {
        {"ov2", (void *)ov2, 2, 1, 16}, {"recm", (void *)recm, 18, 1, 17}, {"recm", (void *)recm, 18, 0, 17},
        {"ov2", (void *)ov2, 2, 0, 17}, {"ovm", (void *)ovm, 17, 0, 18}};
    for (size_t i = 0; i < sizeof ms / sizeof ms[0]; i++) for (int rc = 1; rc <= 2; rc++)
        apply1case('n', ms[i].name, ms[i].code, ms[i].ar, ms[i].nf, ms[i].n, rc);
    /* A tagged scalar (an erased proof): its arguments are dropped. */
    apply1case('k', "-", NULL, 0, 0, 1, 1);
    apply1case('n', "-", NULL, 0, 0, 2, 1);
    apply1case('n', "-", NULL, 0, 0, 17, 1);
}

/* An application through lean_apply_1/2/3 (via 'k') or lean_apply_n. */
static lean_object *apvia(char via, lean_object *f, unsigned n, lean_object **as) {
    return via == 'n' ? lean_apply_n(f, n, as)
        : n == 1 ? lean_apply_1(f, as[0]) : n == 2 ? lean_apply_2(f, as[0], as[1])
        : lean_apply_3(f, as[0], as[1], as[2]);
}

/* The apchain records: a closure of `code` with tagged-scalar fixed
   arguments (lean_box(0) when there is one), applied to n1 tagged scalars (the
   first lean_box(0)), then its result to n2 more. */
static void apchaincase(char via, const char *name, void *code, unsigned ar, unsigned nf, int rc,
                        unsigned n1, unsigned n2) {
    lean_object *as[18];
    apfix[1] = apfix[2] = apfix[3] = NULL;
    for (unsigned i = 0; i < 18; i++) as[i] = lean_box(i == 0 ? 0 : 0x100 + i);
    lean_object *f = lean_alloc_closure(code, ar, nf);
    for (unsigned j = 0; j < nf; j++) lean_closure_set(f, j, lean_box(j == 0 && nf == 1 ? 0 : 0x80 + j));
    if (rc == 2) lean_inc_ref(f);
    uintptr_t addrs[4] = {(uintptr_t)f, 0, 0, 0};
    aplog[0] = 0;
    apnew = 0; apnew_at = 0;
    nlog = 0; logging = 1;
    lean_object *r = apvia(via, f, n1, as);
    /* the closure fix_args built, labelled 1 in the free log */
    if (!lean_is_scalar(r) && (uintptr_t)r != apnew) addrs[1] = (uintptr_t)r;
    if (n2 > 0) r = apvia(via, r, n2, as + n1);
    logging = 0;
    printf("apchain %c %s %x %x %d %x %x %s", via, name, ar, nf, rc, n1, n2, aplog[0] ? aplog : "-");
    apfrees(addrs, 4);
    if (was_freed(addrs[0])) printf(" F");
    else printf(" %d", f->m_rc);
    if (lean_is_scalar(r)) printf(" s%zx\n", (size_t)r);
    else {
        aplog[0] = 0;
        for (unsigned j = 0; j < lean_closure_num_fixed(r); j++) aparg(lean_closure_get(r, j));
        printf(" c%s.%x.%x.%d%s\n", codename(lean_closure_fun(r)), lean_closure_arity(r),
            r->m_cs_sz, r->m_rc, aplog);
    }
}

static void apchains(void) {
    static const struct { const char *name; void *code; unsigned ar, nf, n1, n2; } cs[] = {
        /* one step: saturated (an erased capture), under-applied (the
           result a closure missing one), over-applied (the code returns a
           closure, applied to the rest) */
        {"rec2", (void *)rec2, 2, 1, 1, 0}, {"rec3", (void *)rec3, 3, 2, 1, 0},
        {"rec3", (void *)rec3, 3, 1, 1, 0},
        {"ov2", (void *)ov2, 2, 1, 2, 0},
        /* two steps: under-application, then saturation, over-application,
           or under-application again */
        {"rec3", (void *)rec3, 3, 1, 1, 1}, {"rec3", (void *)rec3, 3, 0, 1, 2},
        {"rec3", (void *)rec3, 3, 0, 2, 1}, {"ov2", (void *)ov2, 2, 0, 1, 2},
        {"rec3", (void *)rec3, 3, 0, 1, 1}};
    for (size_t i = 0; i < sizeof cs / sizeof cs[0]; i++) for (int rc = 1; rc <= 2; rc++) {
        apchaincase('k', cs[i].name, cs[i].code, cs[i].ar, cs[i].nf, rc, cs[i].n1, cs[i].n2);
        apchaincase('n', cs[i].name, cs[i].code, cs[i].ar, cs[i].nf, rc, cs[i].n1, cs[i].n2);
    }
    /* Through lean_apply_n only: a code of arity 18, under-applied, then
       saturated through lean_apply_16 (apply_exact) or lean_apply_m, one
       of them from two distinct captures; and
       an over-application through lean_apply_m after an
       under-application */
    static const struct { const char *name; void *code; unsigned ar, nf, n1, n2; } ms[] = {
        {"recm", (void *)recm, 18, 1, 1, 16}, {"recm", (void *)recm, 18, 0, 1, 17},
        {"recm", (void *)recm, 18, 2, 1, 15},
        {"ov2", (void *)ov2, 2, 0, 1, 17}};
    for (size_t i = 0; i < sizeof ms / sizeof ms[0]; i++) for (int rc = 1; rc <= 2; rc++)
        apchaincase('n', ms[i].name, ms[i].code, ms[i].ar, ms[i].nf, rc, ms[i].n1, ms[i].n2);
}

/* Milestone 3's allocator and panic entry points, lean_inc of an
   object, the RC runs, milestone 4's raw-block frees and milestone 5's
   getters of completed thunks and tasks. */

/* The frame a call must leave alone: two live objects (a constructor
   and a string), snapshotted, and the raw blocks `mallocs` holds, each
   filled with its own byte. */
static lean_object *canary[2];
static size_t canary_n[2];
static unsigned char canary_snap[2][64];
static void canary_init(void) {
    canary[0] = lean_alloc_ctor(3, 2, 8);
    lean_ctor_set(canary[0], 0, lean_box(1));
    lean_ctor_set(canary[0], 1, lean_box(2));
    lean_ctor_set_uint64(canary[0], 2 * sizeof(void *), 0x1122334455667788ULL);
    canary[1] = lean_mk_string("canary");
    for (int i = 0; i < 2; i++) {
        canary_n[i] = lean_object_byte_size(canary[i]);
        memcpy(canary_snap[i], canary[i], canary_n[i]);
    }
}
/* The canaries unchanged: each still in use (by the heap's block
   visitor) before its bytes are read; once one is gone, never read
   again. */
static int canary_gone;
static int canary_same(void) {
    for (int i = 0; !canary_gone && i < 2; i++) if (!block_live(canary[i])) canary_gone = 1;
    if (canary_gone) return 0;
    for (int i = 0; i < 2; i++) if (memcmp(canary_snap[i], canary[i], canary_n[i])) return 0;
    return 1;
}
enum { MAXBLK = 32 };
static unsigned char *blk[MAXBLK];
static size_t blksz[MAXBLK];
static int nblk;
static int blocks_same(void) {
    for (int k = 0; k < nblk; k++)
        for (size_t i = 0; i < blksz[k]; i++) if (blk[k][i] != (unsigned char)(k + 1)) return 0;
    return 1;
}

/* Whether p lies in a block mimalloc's main heap has in use: its block
   visitor, which skips the blocks on the free lists, so that a free is
   seen ending the block's lifetime, not only as a call. */
static uintptr_t visit_want;
static int visit_seen;
static long visit_n;
static bool visit_block(const mi_heap_t *h, const mi_heap_area_t *a, void *b, size_t n, void *arg) {
    (void)h; (void)a; (void)arg;
    if (b) visit_n++;
    if (b && (uintptr_t)b <= visit_want && visit_want < (uintptr_t)b + n) visit_seen = 1;
    return true;
}
/* The view's change across a call: the blocks the main heap has in
   use before and after it (sorted addresses, by its block visitor),
   and the blocks added and removed, printed as ` A:R`, each list of
   tokens `,`-separated or - when empty: r the call's result, I node I
   (the addresses the caller saved), ? any other block. Nothing between
   view_before and view_after may allocate (printf among them), so that
   the fixture's own allocations stay out of the view. */
enum { MAXBS = 1 << 17, MAXD = 32 };
static uintptr_t bs_a[MAXBS], bs_b[MAXBS], *bs_cur;
static long bs_na, bs_nb, bs_n;
static bool visit_collect(const mi_heap_t *h, const mi_heap_area_t *a, void *b, size_t n, void *arg) {
    (void)h; (void)a; (void)n; (void)arg;
    if (!b) return true;
    if (bs_n >= MAXBS) { fprintf(stderr, "contracts: too many blocks in use\n"); exit(1); }
    bs_cur[bs_n++] = (uintptr_t)b;
    return true;
}
static int cmpw(const void *x, const void *y) {
    uintptr_t a = *(const uintptr_t *)x, b = *(const uintptr_t *)y;
    return a < b ? -1 : a > b;
}
static void bs_take(uintptr_t *dst, long *n) {
    bs_cur = dst; bs_n = 0;
    mi_heap_visit_blocks(mi_heap_main(), true, visit_collect, NULL);
    *n = bs_n;
    qsort(dst, (size_t)*n, sizeof *dst, cmpw);
}
static void view_before(void) { bs_take(bs_a, &bs_na); }
static char view_tok[2][MAXD * 16 + 16];
static void view_tokadd(char *buf, uintptr_t w, uintptr_t r, const uintptr_t *addrs, int n, int *cnt) {
    size_t l = strlen(buf);
    if (*cnt >= MAXD) { if (*cnt == MAXD) { snprintf(buf + l, 16, ",?"); (*cnt)++; } return; }
    const char *sep = (*cnt)++ ? "," : "";
    if (r && w == r) { snprintf(buf + l, 16, "%sr", sep); return; }
    for (int i = 0; i < n; i++) if (addrs[i] == w) { snprintf(buf + l, 16, "%s%d", sep, i); return; }
    snprintf(buf + l, 16, "%s?", sep);
}
static void view_after(uintptr_t r, const uintptr_t *addrs, int n) {
    bs_take(bs_b, &bs_nb);
    int na = 0, nr = 0;
    view_tok[0][0] = view_tok[1][0] = 0;
    long i = 0, j = 0;
    while (i < bs_na || j < bs_nb) {
        if (j >= bs_nb || (i < bs_na && bs_a[i] < bs_b[j])) view_tokadd(view_tok[1], bs_a[i++], r, addrs, n, &nr);
        else if (i >= bs_na || bs_b[j] < bs_a[i]) view_tokadd(view_tok[0], bs_b[j++], r, addrs, n, &na);
        else { i++; j++; }
    }
}
static void view_print_bare(void) {
    printf("%s:%s", view_tok[0][0] ? view_tok[0] : "-", view_tok[1][0] ? view_tok[1] : "-");
}
static void view_print(void) { printf(" "); view_print_bare(); }
static int block_live(const void *p) {
    visit_want = (uintptr_t)p; visit_seen = 0;
    mi_heap_visit_blocks(mi_heap_main(), true, visit_block, NULL);
    return visit_seen;
}

/* mi_malloc of each size, the blocks kept live to the end: its address
   (0 for null), mi_usable_size, the frees logged during the call, and
   whether the canaries and every earlier block are unchanged (1; - when
   the call freed, which ends the run's mallocs, so that nothing freed is
   read or freed again). A block is filled over its requested size (no
   further than its usable size); a zero-size block is not accessed,
   though the checker gives it its usable size as its extent. The
   too-large sizes go through a volatile, so that the
   compiler sees no constant above PTRDIFF_MAX. */
static void mallocs(void) {
    for (int i = 0; i < 2; i++) printf("mframe %zx %zx\n", (size_t)canary[i], canary_n[i]);
    static volatile size_t huge[] = {SIZE_MAX, (size_t)PTRDIFF_MAX + 1, (size_t)1 << 62};
    size_t szs[] = {1, 7, 8, 24, 100, 1024, 4096, 70000, (size_t)1 << 20, 0, 0, 0, 0, 0, 0};
    const size_t nszs = sizeof szs / sizeof szs[0];
    for (size_t i = 0; i < nszs + 3; i++) {
        size_t sz = i < nszs ? szs[i] : huge[i - nszs];
        view_before();
        nlog = 0; logging = 1;
        void *p = mi_malloc(sz);
#ifdef MUTATE_LEAK
        /* fixtures.sh's self-test: a call that leaves a block allocated */
        if (!mi_malloc(64)) exit(1);
#endif
        logging = 0;
        view_after((uintptr_t)p, NULL, 0);
        printf("malloc %zx %zx ", sz, (size_t)p);
        size_t us = p ? mi_usable_size(p) : 0;
        if (p) printf("%zx", us); else printf("-");
        if (nlog) {
            /* a call that freed: nothing earlier is read or freed again */
            printf(" %d -", nlog);
            view_print();
            printf("\n");
            nblk = 0;
            return;
        }
        printf(" 0 %d", canary_same() && blocks_same());
        view_print();
        printf("\n");
        /* a block over a live one: reported, then neither touched nor
           kept, and the run ends (nothing is freed twice) */
        for (int k = 0; p && k < nblk; k++) {
            size_t ka = (size_t)blk[k], kn = blksz[k] ? blksz[k] : 1, pn = sz > us ? us : sz;
            if (pn == 0) pn = 1;
            if (!((size_t)p + pn <= ka || ka + kn <= (size_t)p)) { nblk = 0; return; }
        }
        if (p && nblk < MAXBLK) {
            /* a zero-size block's bytes are never touched: its C object
               has no bytes, whatever mi_usable_size says */
            size_t fill = sz > us ? us : sz;
            memset(p, nblk + 1, fill);
            blk[nblk] = p; blksz[nblk] = fill; nblk++;
        }
    }
    for (int k = 0; k < nblk; k++) mi_free(blk[k]);
    nblk = 0;
}

/* mi_free (CALL f) or mi_free_size (CALL s) of a raw block of SZ bytes
   from mi_malloc, between two others of its size: the frees logged
   (node 0 the block, 1 and 2 its neighbours); LIFE B.A.N, whether the
   block was in use before the call (B), after it (A), and both
   neighbours after it (N), by the heap's block visitor; and whether the
   neighbours and the canaries are unchanged (1; - unless the call freed
   exactly the block, so that nothing else freed is read). */
static void mifree(char call, size_t sz) {
    unsigned char *b[3];
    for (int i = 0; i < 3; i++) {
        b[i] = mi_malloc(sz);
        if (!b[i]) { fprintf(stderr, "contracts: mifree's setup allocation failed\n"); exit(1); }
        memset(b[i], 0x40 + i, sz);
    }
    uintptr_t addrs[3] = {(uintptr_t)b[1], (uintptr_t)b[0], (uintptr_t)b[2]};
    int before = block_live(b[1]);
    view_before();
    nlog = 0; logging = 1;
#ifdef MUTATE_NOFREE
    /* fixtures.sh's self-test: a free logged but not made */
    note(b[1], call == 's' ? (long long)sz : -1);
#else
    if (call == 's') mi_free_size(b[1], sz); else mi_free(b[1]);
#endif
#ifdef MUTATE_LEAK
    /* fixtures.sh's self-test: a call that leaves a block allocated */
    if (!mi_malloc(64)) exit(1);
#endif
    logging = 0;
    view_after(0, addrs, 3);
    int only = nlog == 1 && logp[0] == addrs[0];
    int after = block_live((void *)addrs[0]);
    int nb = block_live((void *)addrs[1]) && block_live((void *)addrs[2]);
    printf("mifree %c %zx", call, sz);
    frees(addrs, 3);
    printf(" %d.%d.%d", before, after, nb);
    /* a neighbour freed (logged or not): nothing is read or freed again */
    if (!only || !nb) { printf(" -"); view_print(); printf("\n"); return; }
    int frame = canary_same();
    for (int i = 0; i < 3; i += 2)
        for (size_t j = 0; j < sz; j++) if (b[i][j] != 0x40 + i) frame = 0;
    printf(" %d", frame);
    view_print();
    printf("\n");
    mi_free(b[0]); mi_free(b[2]);
}

/* lean_inc_heartbeat, N times: the frees logged and whether the
   canaries and a live raw block are unchanged after every call (1; -
   when one freed). */
static void heartbeat(int n) {
    unsigned char *b = mi_malloc(64);
    if (!b) { fprintf(stderr, "contracts: heartbeat's setup allocation failed\n"); exit(1); }
    memset(b, 1, 64);
    blk[0] = b; blksz[0] = 64; nblk = 1;
    int same = 1;
    view_before();
    for (int i = 0; i < n; i++) {
        nlog = 0; logging = 1;
        lean_inc_heartbeat();
#ifdef MUTATE_LEAK
        /* fixtures.sh's self-test: a call that leaves a block allocated */
        if (!mi_malloc(64)) exit(1);
#endif
        logging = 0;
#ifdef MUTATE_HEARTBEAT
        /* fixtures.sh's self-test: a heartbeat that writes the frame,
           and undoes it at the next call */
        b[0] ^= 1;
#endif
        if (nlog) {
            view_after(0, NULL, 0);
            printf("heartbeat %d %d -", n, nlog); view_print(); printf("\n");
            nblk = 0; return;
        }
        same &= canary_same() && blocks_same();
    }
    view_after(0, NULL, 0);
    printf("heartbeat %d 0 %d", n, same);
    view_print();
    printf("\n");
    nblk = 0;
    mi_free(b);
}

/* A panic entry point, in a child process (its stderr discarded): how
   the child ended, exit:N or signal:N, or `returned` when the call
   came back (the child then says so through a pipe). The exported entry
   points are called through volatile pointers of types without
   LEAN_NORETURN, so that the compiler cannot assume they do not return
   and the code after each call stays reachable; MUTATE_PANIC points them
   at functions that return. lean.h's checked arithmetic is inline and
   calls lean_internal_panic_overflow directly, so a return there would
   be undefined, not observed: those records show only that the call
   ends the process. */
static size_t panic_huge(void) { static volatile size_t h = (size_t)1 << 62; return h; }
#ifdef MUTATE_PANIC
static void panic_ret0(void) {}
static void panic_ret1(char const *m) { (void)m; }
static void (*volatile panic_oom)(void) = panic_ret0;
static void (*volatile panic_ovf)(void) = panic_ret0;
static void (*volatile panic_msg)(char const *) = panic_ret1;
#else
static void (*volatile panic_oom)(void) = lean_internal_panic_out_of_memory;
static void (*volatile panic_ovf)(void) = lean_internal_panic_overflow;
static void (*volatile panic_msg)(char const *) = lean_internal_panic;
#endif
static void panic1(const char *name) {
    int fd[2];
    if (pipe(fd)) { perror("pipe"); exit(1); }
    fflush(stdout); fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); exit(1); }
    if (pid == 0) {
        close(fd[0]);
        int dn = open("/dev/null", O_WRONLY);
        if (dn >= 0) dup2(dn, 2);
        if (!strcmp(name, "oom")) panic_oom();
        else if (!strcmp(name, "overflow")) panic_ovf();
        else if (!strcmp(name, "internal")) panic_msg("contract fixture");
        else if (!strcmp(name, "mulchecked")) (void)lean_usize_mul_checked(panic_huge(), 8);
        else if (!strcmp(name, "addchecked")) (void)lean_usize_add_checked(SIZE_MAX, panic_huge());
        else if (!strcmp(name, "allocobject")) (void)lean_alloc_object(panic_huge());
        if (write(fd[1], "R", 1) != 1) _exit(3);
        _exit(0);
    }
    close(fd[1]);
    char c;
    int returned = read(fd[0], &c, 1) == 1;
    close(fd[0]);
    int st;
    if (waitpid(pid, &st, 0) < 0) { perror("waitpid"); exit(1); }
    printf("panic %s ", name);
    if (returned) printf("returned\n");
    else if (WIFEXITED(st)) printf("exit:%d\n", WEXITSTATUS(st));
    else if (WIFSIGNALED(st)) printf("signal:%d\n", WTERMSIG(st));
    else printf("?\n");
}

/* lean_inc of a constructor (one field lean_box(5), eight scalar bytes
   0x0807060504030201) at count RC: its 24 bytes before and after, the
   frees logged, and whether the canaries are unchanged (1; - when it
   freed). */
static void incobj(int rc) {
    lean_object *o = lean_alloc_ctor(0, 1, 8);
    lean_ctor_set(o, 0, lean_box(5));
    lean_ctor_set_uint64(o, sizeof(void *), 0x0807060504030201ULL);
    o->m_rc = rc;
    uintptr_t oa = (uintptr_t)o;
    unsigned char before[24];
    memcpy(before, o, 24);
    uintptr_t ia[1] = {oa};
    view_before();
    nlog = 0; logging = 1;
    lean_inc(o);
#ifdef MUTATE_LEAK
    /* fixtures.sh's self-test: a call that leaves a block allocated */
    if (!mi_malloc(64)) exit(1);
#endif
    logging = 0;
    view_after(0, ia, 1);
#ifdef MUTATE_INC
    /* fixtures.sh's self-test: an increment that writes the frame */
    ((unsigned char *)canary[1])[sizeof(lean_string_object)] ^= 1;
#endif
    if (nlog) {
        printf("incobj %d - ", rc);
        hex(before, 24);
        printf(" - %d -", nlog);
        view_print();
        printf("\n");
        return;
    }
    printf("incobj %d %d ", rc, o->m_rc);
    hex(before, 24);
    printf(" ");
    hex((void *)oa, 24);
    printf(" 0 %d", canary_same());
    view_print();
    printf("\n");
#ifdef MUTATE_INC
    ((unsigned char *)canary[1])[sizeof(lean_string_object)] ^= 1;
#endif
}

/* An object's 8 header bytes and then its n slot words, each word that
   is node I's address (in addrs) printed as 4096 * (I + 1), a tagged
   scalar or null as it is, and any other word as `?`. */
static void hexslots(const unsigned char *p, int n, const uintptr_t *addrs, int nn) {
    printf(" ");
    hex(p, 8);
    for (int j = 0; j < n; j++) {
        uintptr_t w;
        memcpy(&w, p + 8 + (size_t)j * sizeof(w), sizeof(w));
        int known = (w & 1) != 0 || w == 0;
        for (int i = 0; !known && i < nn; i++)
            if (w == addrs[i]) { w = 4096 * (uintptr_t)(i + 1); known = 1; }
        if (known) hex(&w, sizeof(w)); else printf("?");
    }
}

/* A word as a token: nI for node I, sW for a tagged scalar, ? else. */
static void wordtok(lean_object *w, const uintptr_t *addrs, int nn) {
    if (lean_is_scalar(w)) { printf(" s%zx", (size_t)w); return; }
    for (int i = 0; i < nn; i++) if ((uintptr_t)w == addrs[i]) { printf(" n%d", i); return; }
    printf(" ?");
}

/* lean_thunk_get of a forced thunk (lean_thunk_pure, KIND tget) or
   lean_task_get of a completed task (lean_task_pure, KIND taskget),
   node 0, whose value (node 1) is lean_box(7) (VK s) or the string "hi"
   (VK t), at count MODE: 1, 2, m (lean_mark_mt, the value too) or p
   (lean_mark_persistent, the value too). Recorded: the object's header
   and two slots before, the value's bytes before (- for a scalar), the
   result, the frees, and both again after. */
static void getcompleted(int task, char vk, char mode) {
    lean_object *v = vk == 's' ? lean_box(7) : mk('t', 0, 3);
    lean_object *t = task ? lean_task_pure(v) : lean_thunk_pure(v);
    if (mode == '2') lean_inc_ref(t);
    if (mode == 'm') lean_mark_mt(t);
    if (mode == 'p') lean_mark_persistent(t);
    uintptr_t addrs[2] = {(uintptr_t)t, (uintptr_t)v};
    int nn = vk == 's' ? 1 : 2;
    size_t vn = sizeof(lean_string_object) + 3;
    unsigned char tb[24], vb[64];
    memcpy(tb, t, 24);
    if (vk != 's') memcpy(vb, v, vn);
    int trc = t->m_rc;
    view_before();
    nlog = 0; logging = 1;
    lean_object *r = task ? lean_task_get(t) : lean_thunk_get(t);
#ifdef MUTATE_LEAK
    /* fixtures.sh's self-test: a call that leaves a block allocated */
    if (!mi_malloc(64)) exit(1);
#endif
    logging = 0;
    view_after(0, addrs, nn);
#ifdef MUTATE_GET
    /* fixtures.sh's self-test: a get that clears the value slot */
    if (!task) lean_to_thunk(t)->m_value = NULL; else lean_to_task(t)->m_value = NULL;
#endif
#ifdef MUTATE_GETFRAME
    /* fixtures.sh's self-test: a get that writes the frame */
    ((unsigned char *)canary[1])[sizeof(lean_string_object)] ^= 1;
#endif
    if (was_freed(addrs[0]) || (nn > 1 && was_freed(addrs[1]))) {
        fprintf(stderr, "contracts: a get freed its object or value\n"); exit(1);
    }
    int frame = canary_same();
    printf("%s %c %d", task ? "taskget" : "tget", vk, trc);
    hexslots(tb, 2, addrs, nn);
    if (vk == 's') printf(" -"); else { printf(" "); hex(vb, vn); }
    wordtok(r, addrs, nn);
    frees(addrs, nn);
    hexslots((const unsigned char *)t, 2, addrs, nn);
    if (vk == 's') printf(" -"); else { printf(" "); hex(v, vn); }
    printf(" %d", frame);
    view_print();
    printf("\n");
#ifdef MUTATE_GET
    if (!task) lean_to_thunk(t)->m_value = v; else lean_to_task(t)->m_value = v;
#endif
#ifdef MUTATE_GETFRAME
    ((unsigned char *)canary[1])[sizeof(lean_string_object)] ^= 1;
#endif
    /* the fixture's own reference (two at count 2); persistent ones leak */
    /* (not when the get changed them: they are left to the process's end) */
    int intact = !memcmp(tb, t, 24) && (vk == 's' || !memcmp(vb, v, vn)) && nlog == 0;
    if (mode != 'p' && intact) { if (mode == '2') lean_dec_ref(t); lean_dec_ref(t); }
}

/* A word as hexslots prints it: node I's address as 4096 * (I + 1), a
   tagged scalar or null as it is, any other word as `?`. */
static void hexword(uintptr_t w, const uintptr_t *addrs, int nn) {
    int known = (w & 1) != 0 || w == 0;
    for (int i = 0; !known && i < nn; i++)
        if (w == addrs[i]) { w = 4096 * (uintptr_t)(i + 1); known = 1; }
    if (known) hex(&w, sizeof(w)); else printf("?");
}

/* A graph node's bytes, I:BYTES:SPARE, read within the bounds its
   description gives (node_used, node_extent), not its header's: BYTES
   what its representation reads (a constructor's header and fields, an
   array's header, sizes and elements, each pointer word printed by
   hexword; a byte array's or a string's header, sizes and data, its NUL
   included), SPARE the bytes after them up to its extent (- for none),
   which mk filled with 0x5a. */
static void hexnode(lean_object *o, const node *g, const uintptr_t *addrs, int nn) {
    const unsigned char *p = (const unsigned char *)o;
    size_t u = node_used(g->kind, g->nf, g->cap), e = node_extent(g->kind, g->nf, g->cap);
    if (g->kind == 'c' || g->kind == 'a') {
        size_t h = g->kind == 'c' ? 8 : sizeof(lean_array_object);
        hex(p, h);
        for (size_t off = h; off < u; off += 8) {
            uintptr_t w;
            memcpy(&w, p + off, sizeof(w));
            hexword(w, addrs, nn);
        }
    } else hex(p, u);
    printf(":");
    if (e > u) hex(p + u, e - u); else printf("-");
}

/* The bytes of every live node, - for none. */
static void hexlive(lean_object *const *objs, const node *g, const int *dead, const uintptr_t *addrs, int n) {
    int any = 0;
    for (int i = 0; i < n; i++) {
        if (dead[i]) continue;
        printf("%s%d:", any ? "," : "", i);
        hexnode(objs[i], &g[i], addrs, n);
        any = 1;
    }
    if (!any) printf("-");
}

/* An RC run: the graph g (as for `graph`), with the external references
   EXT (I.K, K references to node I, the fixture's), its nodes' bytes
   (INIT, as hexlive prints them), then the steps ops, iN lean_inc, dN
   lean_dec, cN lean_dec_ref_cold of node N, each recorded as
   OP/FREES/INUSE/VIEW/FRAME/AFTER: the frees during the step (as for
   del); the nodes whose blocks the heap still has in use, by its block
   visitor (- for none); the view's change (A:R, as view_print prints
   it, without its leading space); whether the canaries are unchanged (1); and the
   bytes of the nodes still live after it. A node is read only while the
   free log does not show it freed and the heap has its block in use. A
   step that changes a surviving node past its count ends the run. */
static void rcrun(const node *g, int n, const char *ext, const char *const *ops, int nops) {
    lean_object *objs[8];
    uintptr_t addrs[8];
    int dead[8] = {0};
    for (int i = 0; i < n; i++) { objs[i] = mk(g[i].kind, g[i].nf, g[i].cap); addrs[i] = (uintptr_t)objs[i]; }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < g[i].nf; j++) {
            lean_object *w = g[i].f[j] >= 0 ? objs[g[i].f[j]] : (lean_object *)(size_t)(-g[i].f[j]);
            if (g[i].kind == 'c') lean_ctor_set(objs[i], j, w);
            else lean_array_set_core(objs[i], j, w);
        }
        objs[i]->m_rc = g[i].rc;
    }
    printf("rcrun ");
    for (int i = 0; i < n; i++) {
        printf("%s%c.%d.%x", i ? "," : "", g[i].kind, g[i].rc, g[i].cap);
        for (int j = 0; j < g[i].nf; j++) {
            if (g[i].f[j] >= 0) printf(".n%lld", g[i].f[j]); else printf(".s%llx", -g[i].f[j]);
        }
    }
    printf(" %s ", ext);
    /* each node's bytes after m_rc, which no step of a run changes */
    unsigned char snapb[8][128];
    for (int i = 0; i < n; i++) {
        if (!block_live(objs[i])) { fprintf(stderr, "contracts: an rcrun node not in use\n"); exit(1); }
        size_t e = node_extent(g[i].kind, g[i].nf, g[i].cap);
        if (e > sizeof snapb[i]) { fprintf(stderr, "contracts: an rcrun node too large\n"); exit(1); }
        memcpy(snapb[i], objs[i], e);
    }
    hexlive(objs, g, dead, addrs, n);
    for (int s = 0; s < nops; s++) {
        int k = atoi(ops[s] + 1);
        if (k < 0 || k >= n || dead[k]) { fprintf(stderr, "contracts: rcrun step on a dead node\n"); exit(1); }
#ifdef MUTATE_RCNOFREE
        nofree = ops[s][0] == 'c' ? addrs[k] : 0;
#endif
        view_before();
        nlog = 0; logging = 1;
        if (ops[s][0] == 'i') lean_inc(objs[k]);
        else if (ops[s][0] == 'd') lean_dec(objs[k]);
        else lean_dec_ref_cold(objs[k]);
#ifdef MUTATE_RCALLOC
        /* fixtures.sh's self-test: a step that leaves a block allocated */
        if (!mi_malloc(64)) exit(1);
#endif
        logging = 0;
        view_after(0, addrs, n);
#ifdef MUTATE_RCTAG
        /* fixtures.sh's self-test: a drop that changes a survivor's tag */
        if (ops[s][0] == 'd' && n > 1 && !was_freed(addrs[n - 1]) && g[n - 1].kind == 'c')
            objs[n - 1]->m_tag = 7;
#endif
        printf(" %s/", ops[s]);
        if (nlog == 0) printf("-");
        for (int i = 0; i < nlog; i++) {
            int q = -1;
            for (int j = 0; j < n; j++) if (addrs[j] == logp[i] && !dead[j]) q = j;
            printf("%s", i ? "," : "");
            if (q < 0) printf("?"); else printf("%d", q);
            if (logsz[i] < 0) printf(".-"); else printf(".%llx", logsz[i]);
        }
#ifdef MUTATE_RCNOFREE
        nofree = 0;
#endif
        printf("/");
        int any = 0;
        for (int i = 0; i < n; i++) {
            if (dead[i]) continue;
            int inuse = block_live((void *)addrs[i]);
            if (inuse) { printf("%s%d", any ? "," : "", i); any = 1; }
            if (was_freed(addrs[i]) || !inuse) dead[i] = 1;
        }
        if (!any) printf("-");
        printf("/");
        view_print_bare();
        printf("/%d/", canary_same());
        hexlive(objs, g, dead, addrs, n);
        /* a survivor changed past its count: the run ends here, so that
           no later step runs on a damaged graph */
        int damaged = 0;
        for (int i = 0; i < n; i++)
            if (!dead[i] && memcmp(snapb[i] + 4, (unsigned char *)objs[i] + 4,
                                   node_extent(g[i].kind, g[i].nf, g[i].cap) - 4)) damaged = 1;
        if (damaged) break;
    }
    printf("\n");
}

static void rcruns(void) {
    const int MT1 = -1, STICKY = INT_MIN + 0x10000000 + 5;
    /* a chain, the node 1 also held outside: increments, drops, a cold
       drop at count 1 */
    { node g[] = {{'c', 1, 0, 1, {1}}, {'t', 2, 6, 0, {0}}};
      const char *ops[] = {"i0", "i1", "d0", "d1", "d0", "c1"};
      rcrun(g, 2, "0.1,1.1", ops, 6); }
    /* a multi-threaded diamond: cold drop of the root, then the shared
       array's last reference */
    { node g[] = {{'c', MT1, 0, 2, {1, 2}}, {'c', MT1, 0, 1, {3}}, {'c', MT1, 0, 1, {3}},
                  {'a', -2, 1, 1, {-7}}};
      const char *ops[] = {"i3", "i0", "d0", "c0", "d3"};
      rcrun(g, 4, "0.1", ops, 5); }
    /* a cycle the drop leaves alive, still exactly counted */
    { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 2, 0, 1, {2}}, {'c', 1, 0, 1, {1}}};
      const char *ops[] = {"d0", "i1", "i2", "d1", "d2"};
      rcrun(g, 3, "0.1", ops, 5); }
    /* a shared byte array twice in an array, a persistent child, and
       one in the sticky-drop band (increments apply, drops do not) */
    { node g[] = {{'a', 1, 4, 4, {1, 1, 2, 3}}, {'s', 3, 8, 0, {0}}, {'c', 0, 0, 0, {0}},
                  {'c', STICKY, 0, 0, {0}}};
      const char *ops[] = {"i2", "d1", "i0", "d0", "i3", "d2", "d0", "d3"};
      rcrun(g, 4, "0.1,1.1", ops, 8); }
}

/* Allocator backing (ASSUMED-BACKING-C): the `bk` and `bkg` records.
   An object's description, K.RC.E.SZ.CAP.BLK.U: K its kind by tag (c a
   constructor, a an array, s a scalar array, t a string, l a closure, r
   a ref, k a task, x anything else), RC its count, E (hex, like the
   rest) a constructor's object fields, a scalar array's element size, a
   string's length, a closure's fixed arguments (else 0), SZ a
   constructor's or task's m_cs_sz, an array's, scalar array's or
   string's m_size, a closure's arity (else 0), CAP its m_capacity (0
   for the rest), BLK the size the allocator was asked for at the live
   block starting at it (`-` for none, from the block log), U
   mi_usable_size at such a block when mimalloc's heap holds it (`-`
   when not, or no block). */
static int bk_readable(lean_object *o, size_t span);
/* The bytes of an object's header struct, by its tag (its first 8
   bytes read). */
static size_t bk_hdr(lean_object *o) {
    switch (lean_ptr_tag(o)) {
    case LeanArray: return sizeof(lean_array_object);
    case LeanScalarArray: return sizeof(lean_sarray_object);
    case LeanString: return sizeof(lean_string_object);
    case LeanClosure: return sizeof(lean_closure_object);
    default: return sizeof(lean_object);
    }
}
/* Whether the walk and the descriptions may read an object's header:
   its first 8 bytes, then its header struct, inside a live block or the
   region. */
static int bk_hdr_ok(lean_object *o) {
    return bk_readable(o, sizeof(lean_object)) && bk_readable(o, bk_hdr(o));
}
static void bk_desc(char *buf, size_t n, lean_object *o) {
    if (lean_is_scalar(o)) { snprintf(buf, n, "-"); return; }
    /* unreadable: a description contractcheck rejects */
    if (!bk_hdr_ok(o)) { snprintf(buf, n, "unreadable"); return; }
    unsigned t = lean_ptr_tag(o);
    char k = 'x';
    size_t e = 0, sz = 0, cap = 0;
    if (t <= LeanMaxCtorTag) { k = 'c'; e = lean_ctor_num_objs(o); sz = o->m_cs_sz; }
    else switch (t) {
    case LeanArray: k = 'a'; sz = lean_array_size(o); cap = lean_array_capacity(o); break;
    case LeanScalarArray: k = 's'; e = o->m_other; sz = lean_sarray_size(o); cap = lean_sarray_capacity(o); break;
    case LeanString: k = 't'; e = lean_string_len(o); sz = lean_string_size(o); cap = lean_string_capacity(o); break;
    case LeanClosure: k = 'l'; e = lean_closure_num_fixed(o); sz = lean_closure_arity(o); break;
    case LeanRef: k = 'r'; break;
    case LeanTask: k = 'k'; sz = o->m_cs_sz; break;
    default: break;
    }
    int w = snprintf(buf, n, "%c.%d.%zx.%zx.%zx.", k, o->m_rc, e, sz, cap);
    size_t b = blk_size(o);
    if (b) w += snprintf(buf + w, n - w, "%zx", b); else w += snprintf(buf + w, n - w, "-");
    /* mi_usable_size only at a logged block's base (not at an interior
       address, a compacted region's objects) */
    if (b && mi_is_in_heap_region(o)) snprintf(buf + w, n - w, ".%zx", mi_usable_size(o));
    else snprintf(buf + w, n - w, ".-");
}

/* The bytes an object's fields that the walk reads span, from its
   header: a constructor's object fields, an array's elements (its size,
   rejected past its capacity: 0), a closure's fixed arguments, else 0. */
static size_t bk_span(lean_object *o, size_t *nf) {
    *nf = 0;
    if (!bk_hdr_ok(o)) return 0;
    if (lean_is_ctor(o)) { *nf = lean_ctor_num_objs(o); return sizeof(lean_ctor_object) + 8 * *nf; }
    if (lean_is_array(o)) {
        size_t sz = lean_array_size(o);
        /* a size past the capacity, or past 2^20 elements, read nothing
           (the span's product cannot overflow) */
        if (sz > lean_array_capacity(o) || sz > ((size_t)1 << 20)) return 0;
        *nf = sz;
        return sizeof(lean_array_object) + 8 * sz;
    }
    if (lean_is_closure(o)) { *nf = lean_closure_num_fixed(o); return sizeof(lean_closure_object) + 8 * *nf; }
    return 0;
}
/* The region the walk may read outside the block log: a compacted
   region's buffer while its records are printed, else empty. */
static uintptr_t bk_rlo, bk_rhi;
/* The objects reachable from r through constructor fields, array
   elements and closures' fixed arguments, r first, breadth first, each once: a node's fields read
   only when it is a live block (the block log) or inside the region,
   covering the fields read. With slots, kids[i] lists node i's
   children's indices or tagged scalars' words, in slot order, sc[i]
   which are scalars, nk[i] their number; without, only the nodes are
   found (a state's wide arrays). */
enum { BKR = 1024, BKF = 64 };
static lean_object *bk_seen[BKR];
/* a slot: a node's index, or (bk_sc) a tagged scalar's word */
static uintptr_t bk_kids[BKR][BKF];
static unsigned char bk_sc[BKR][BKF];
static int bk_nseen, bk_nk[BKR];
static int bk_readable(lean_object *o, size_t span) {
    if (lean_is_scalar(o)) return 0;
    uintptr_t a = (uintptr_t)o;
    size_t b = blk_size(o);
    /* a live block's base: both its request and mimalloc's usable size
       cover the span (mi_usable_size only on a block's base) */
    if (b) return span <= b && mi_is_in_heap_region(o) && span <= mi_usable_size(o);
    return bk_rlo <= a && a < bk_rhi && span <= bk_rhi - a;
}
static void bk_walk(lean_object *r, int slots) {
    bk_nseen = 0;
    if (lean_is_scalar(r)) return;
    bk_seen[bk_nseen++] = r;
    for (int k = 0; k < bk_nseen; k++) {
        lean_object *o = bk_seen[k];
        bk_nk[k] = 0;
        size_t m, span = bk_span(o, &m);
        if (!bk_readable(o, span)) m = 0;
        for (size_t j = 0; j < m; j++) {
            lean_object *c = lean_is_ctor(o) ? lean_ctor_get(o, j)
                : lean_is_array(o) ? lean_array_get_core(o, j) : lean_closure_get(o, j);
            if (slots && bk_nk[k] == BKF) { fprintf(stderr, "contracts: a node of over %d fields\n", BKF); exit(1); }
            if (lean_is_scalar(c)) {
                if (slots) { bk_sc[k][bk_nk[k]] = 1; bk_kids[k][bk_nk[k]++] = (uintptr_t)c; }
                continue;
            }
            int at = -1;
            for (int i = 0; at < 0 && i < bk_nseen; i++) if (bk_seen[i] == c) at = i;
            if (at < 0) {
                if (bk_nseen == BKR) { fprintf(stderr, "contracts: a walk over %d objects\n", BKR); exit(1); }
                at = bk_nseen;
                bk_seen[bk_nseen++] = c;
            }
            if (slots) { bk_sc[k][bk_nk[k]] = 0; bk_kids[k][bk_nk[k]++] = (uintptr_t)at; }
        }
    }
}
/* A live object at a (no logged free, and a live block starting there,
   the block log's): safe to read and to drop. */
static int bk_live(uintptr_t a) { return !was_freed(a) && blk_size((void *)a) != 0; }
/* Its description after the call: F freed (a logged free), X gone
   without one (no live block), else the description. */
static void bk_after(char *buf, size_t n, uintptr_t a) {
    if (was_freed(a)) snprintf(buf, n, "F");
    else if (!blk_size((void *)a)) snprintf(buf, n, "X");
    else bk_desc(buf, n, (lean_object *)a);
}

static lean_object *bk_str(size_t len, size_t cap) {
    lean_object *o = lean_alloc_string(len + 1, cap, len);
    char *c = (char *)lean_string_cstr(o);
    for (size_t i = 0; i < len; i++) c[i] = (char)('a' + i % 26);
    c[len] = 0;
    return o;
}
static lean_object *bk_sarr(unsigned esz, size_t sz, size_t cap) {
    lean_object *o = lean_alloc_sarray(esz, sz, cap);
    memset(lean_sarray_cptr(o), 'a', esz * sz);
    return o;
}
static lean_object *bk_arr(size_t sz, size_t cap) {
    lean_object *o = lean_alloc_array(sz, cap);
    for (size_t i = 0; i < sz; i++) lean_array_set_core(o, i, lean_box(i));
    return o;
}
static lean_object *bk_floats(size_t sz) {
    lean_object *o = lean_alloc_array(sz, sz);
    for (size_t i = 0; i < sz; i++) lean_array_set_core(o, i, lean_box_float(0.5 * (double)i));
    return o;
}
static lean_object *bk_list(const char *s) {
    lean_object *l = lean_box(0);
    for (size_t i = strlen(s); i > 0; i--) {
        lean_object *c = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(c, 0, lean_box_uint32((unsigned char)s[i - 1]));
        lean_ctor_set(c, 1, l);
        l = c;
    }
    return l;
}
static lean_object *bk_f3(lean_object *a, lean_object *b, lean_object *c) { (void)b; (void)c; return a; }
/* the thread the spawned task's closure ran on, for `bktask` */
static pthread_t bk_main;
static int bk_onworker = -1;
static lean_object *bk_taskfn(lean_object *u) {
    (void)u;
    __atomic_store_n(&bk_onworker, !pthread_equal(pthread_self(), bk_main), __ATOMIC_RELEASE);
    return lean_box(3);
}

/* `bk NAME BEFORE AFTER RES KIDS OPS FREES`: a call on one object
   argument (node 0; - for a call without one). BEFORE its description
   before the call (its count RC set to 1, to 2 with the fixture's
   reference kept, or to -1 through lean_mark_mt), AFTER after it (as
   `bk_after`; - without an argument), RES `=` when the result is the
   argument, live, else its description, KIDS the descriptions of the
   other objects reachable from the result (`bk_walk`), OPS each
   borrowed operand's descriptions before and after, D/D' (nodes 1...),
   FREES as for del. */
enum { BKO = 2 };
static lean_object *bk_a, *bk_op[BKO];
static uintptr_t bk_addr[1 + BKO];
static char bk_opbefore[BKO][128];
static int bk_held, bk_nop;
static unsigned long long bk_epoch;
static void bk_print(lean_object *o) { char b[128]; bk_desc(b, sizeof b, o); printf(" %s", b); }
static void bk_begin(const char *name, lean_object *a, int rc) {
    bk_a = a; bk_addr[0] = (uintptr_t)a; bk_held = 0;
    if (a) {
        if (rc == 2) { lean_inc(a); bk_held = 1; }
        if (rc == -1) lean_mark_mt(a);
    }
    for (int i = 0; i < bk_nop; i++) {
        bk_addr[1 + i] = (uintptr_t)bk_op[i];
        bk_desc(bk_opbefore[i], sizeof bk_opbefore[i], bk_op[i]);
    }
    printf("bk %s", name);
    if (a) bk_print(a); else printf(" -");
    bk_epoch = blk_now();
    nlog = 0; logging = 1;
}
/* `borrowed`: the call borrowed the argument, the fixture's reference
   to drop after it. Only live objects are read or dropped. */
static void bk_end(lean_object *r, int borrowed) {
    logging = 0;
    char b[128];
    int live = bk_addr[0] && bk_live(bk_addr[0]);
    if (!bk_addr[0]) printf(" -"); else { bk_after(b, sizeof b, bk_addr[0]); printf(" %s", b); }
    int same = live && (uintptr_t)r == bk_addr[0];
    if (same) printf(" =");
    else {
        /* + when the result's block was allocated during the call */
        bk_print(r);
        printf("@%c", !lean_is_scalar(r) && blk_seq(r) > bk_epoch ? '+' : '-');
    }
    bk_walk(r, 0);
    if (bk_nseen <= 1) printf(" -");
    for (int i = 1; i < bk_nseen; i++) { bk_desc(b, sizeof b, bk_seen[i]); printf("%s%s", i > 1 ? "," : " ", b); }
    if (bk_nop == 0) printf(" -");
    for (int i = 0; i < bk_nop; i++) {
        bk_after(b, sizeof b, bk_addr[1 + i]);
        printf("%s%s/%s", i ? "," : " ", bk_opbefore[i], b);
    }
    frees(bk_addr, 1 + bk_nop);
    printf("\n");
    /* a borrowed operand gone: the later calls would read it, so stop
       (the record above already fails the check) */
    for (int i = 0; i < bk_nop; i++)
        if (!bk_live(bk_addr[1 + i])) {
            fflush(stdout);
            fprintf(stderr, "contracts: bk: a borrowed operand was freed\n");
            _exit(1);
        }
    /* drop the references the record shows: the argument's only when
       its count covers them (else leak, the record failing its count) */
    int drops = same + (live && bk_held) + (live && borrowed);
    if (live && drops) {
        long long c = ((lean_object *)bk_addr[0])->m_rc;
        if (c < 0) c = -c;
        if (c < drops) drops = 0;
        for (int i = 0; i < drops; i++) lean_dec((lean_object *)bk_addr[0]);
    }
    if (!same && (lean_is_scalar(r) || bk_live((uintptr_t)r))) lean_dec(r);
    bk_nop = 0;
}
#define BK(name, mkarg, rc, call) \
    do { lean_object *A = (mkarg); bk_begin(name, A, rc); bk_end((call), 0); } while (0)
#define BKB(name, mkarg, rc, call) \
    do { lean_object *A = (mkarg); bk_begin(name, A, rc); bk_end((call), 1); } while (0)
/* with a borrowed operand */
#define BKO1(name, mkarg, rc, op, call) \
    do { bk_op[0] = (op); bk_nop = 1; BK(name, mkarg, rc, call); } while (0)

/* `bkg NAME SRC RES EXTRA FREES`: a call on a graph: SRC each source
   node's descriptions before and after the call, D/D' (D' as
   `bk_after`), RES each object reachable from the result (`bk_walk`) as
   D@ID>SLOTS, ID nI when it is source node I, rW when it starts in the
   compacted region, W (hex) the region's bytes from its start, + when
   its block was allocated during the call,
   else -, SLOTS its fields in order, each a child's index in RES or sW
   the tagged scalar W, joined by + (- for none), EXTRA the descriptions of the objects reachable
   from the other object the call returns (the stateful max sharing's
   state; - for none), FREES as for del, the nodes the source's. */
enum { BKN = 8 };
static lean_object *bkg_src[BKN];
static uintptr_t bkg_addr[BKN];
static char bkg_before[BKN][128];
static int bkg_n;
/* the root's count at entry, and whether every result object in the
   compacted region is at count 0 (the read-back's invariant) */
static int bkg_rc0, bkg_rzero;
/* The source graph: a constructor (node 0) of a string, an array of an
   equal string and a byte array, the byte array again (shared), and a
   constructor of a scalar. */
static lean_object *bkg_build(void) {
    lean_object *s1 = bk_str(5, 8), *s2 = bk_str(5, 8), *b = bk_sarr(1, 3, 8);
    lean_object *arr = lean_alloc_array(2, 4);
    lean_array_set_core(arr, 0, s2);
    lean_array_set_core(arr, 1, b);
    lean_inc(b);
    lean_object *c2 = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(c2, 0, lean_box(5));
    lean_object *root = lean_alloc_ctor(0, 4, 0);
    lean_ctor_set(root, 0, s1);
    lean_ctor_set(root, 1, arr);
    lean_ctor_set(root, 2, b);
    lean_ctor_set(root, 3, c2);
    lean_object *ns[] = {root, s1, arr, s2, b, c2};
    bkg_n = 6;
    for (int i = 0; i < bkg_n; i++) bkg_src[i] = ns[i];
    return root;
}
/* `refs`: the fixture's references to the root beyond the one built */
static void bkg_begin(const char *name, lean_object *root, int refs) {
    for (int i = 0; i < refs; i++) lean_inc(root);
    bkg_rc0 = root->m_rc;
    for (int i = 0; i < bkg_n; i++) {
        bkg_addr[i] = (uintptr_t)bkg_src[i];
        bk_desc(bkg_before[i], sizeof bkg_before[i], bkg_src[i]);
    }
    printf("bkg %s", name);
    bk_epoch = blk_now();
    nlog = 0; logging = 1;
}
/* Whether every source node is live and the root at its entry count
   (every call keeps it: the borrowing ones, and the stateful max
   sharing's state the reference it consumes), so that the fixture may
   drop its references. */
static int bkg_end2(lean_object *r, lean_object *extra) {
    logging = 0;
    int live = 1;
    bkg_rzero = 1;
    char b[128];
    for (int i = 0; i < bkg_n; i++) {
        bk_after(b, sizeof b, bkg_addr[i]);
        live &= bk_live(bkg_addr[i]);
        printf("%s%s/%s", i ? "," : " ", bkg_before[i], b);
    }
    if (live && bkg_src[0]->m_rc != bkg_rc0) live = 0;
    bk_walk(r, 1);
    if (bk_nseen == 0) printf(" -");
    for (int i = 0; i < bk_nseen; i++) {
        uintptr_t a = (uintptr_t)bk_seen[i];
        bk_desc(b, sizeof b, bk_seen[i]);
        printf("%s%s@", i ? "," : " ", b);
        int src = -1;
        for (int j = 0; j < bkg_n; j++) if (bkg_addr[j] == a) src = j;
        if (src >= 0) printf("n%d", src);
        else if (bk_rlo <= a && a < bk_rhi) {
            printf("r%zx", (size_t)(bk_rhi - a));
            if (bk_seen[i]->m_rc != 0) bkg_rzero = 0;
        }
        else if (blk_seq(bk_seen[i]) > bk_epoch) printf("+");
        else printf("-");
        printf(">");
        if (bk_nk[i] == 0) printf("-");
        for (int j = 0; j < bk_nk[i]; j++) {
            uintptr_t v = bk_kids[i][j];
            if (!bk_sc[i][j]) printf("%s%zu", j ? "+" : "", (size_t)v);
            else printf("%ss%zx", j ? "+" : "", (size_t)v);
        }
    }
    if (extra) bk_walk(extra, 0); else bk_nseen = 0;
    if (bk_nseen == 0) printf(" -");
    for (int i = 0; i < bk_nseen; i++) { bk_desc(b, sizeof b, bk_seen[i]); printf("%s%s", i ? "," : " ", b); }
    frees(bkg_addr, bkg_n);
    printf("\n");
    return live;
}
static int bkg_end(lean_object *r) { return bkg_end2(r, NULL); }

/* Not declared by lean.h: `Runtime.deepCopy` (io.cpp:1704), the
   compacted regions' `CompactedRegion.save`, `read` and `free`
   (library/module.cpp:271, 450, 649), `String.fromUTF8!`'s and
   `String.toUTF8`'s exports (object.cpp:1725, 1736), `ByteArray.copySlice`'s
   (object.cpp:2337), two literal constructors (object.cpp:1720, 2355),
   `ShareCommon.shareCommon` (sharecommon.cpp:455) and
   `ShareCommon.State.shareCommon` (sharecommon.cpp:283), which
   `@[extern]` code calls with these prototypes; and of the Lean
   library, `Lean.ShareCommon.objectFactory`
   (Lean/Util/ShareCommon.lean:18) with its module's initializer and
   `ShareCommon.State.mk`'s implementation (Init/ShareCommon.lean:84). */
lean_object *lean_runtime_deep_copy(lean_object *o);
lean_object *lean_compacted_region_save(lean_object *fname, lean_object *mod, lean_object *data,
    lean_object *deps, lean_object *prev, uint8_t allow_closures);
lean_object *lean_compacted_region_read(lean_object *fname, lean_object *deps);
lean_object *lean_compacted_region_free(lean_object *region);
lean_object *lean_string_from_utf8_unchecked(lean_object *a);
lean_object *lean_string_to_utf8(lean_object *s);
/* borrowing its argument: `def ShareCommon.shareCommon (a : @& α) : α`
   (sharecommon.cpp:454) */
lean_object *lean_sharecommon_quick(lean_object *a);
lean_object *lean_state_sharecommon(lean_object *tc, lean_object *s, lean_object *a);
lean_object *lean_mk_ascii_string_unchecked(const char *s);
lean_object *lean_byte_array_copy_slice(lean_object *src, lean_object *src_off, lean_object *dest,
    lean_object *dest_off, lean_object *len, uint8_t exact);
lean_object *lean_mk_byte_array_unchecked(const char *s, size_t sz);
void lean_initialize_minimal(void);
lean_object *initialize_Lean_Util_ShareCommon(uint8_t builtin);
extern lean_object *l_Lean_ShareCommon_objectFactory;
lean_object *l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(lean_object *f);

static void bk_ok(lean_object *res, const char *what) {
    if (lean_io_result_is_ok(res)) return;
    fprintf(stderr, "contracts: %s failed\n", what);
    exit(1);
}

/* A compaction (`compacted_region_save`, which runs object_compactor
   over the graph, compact.cpp) to a file in the fixture's work
   directory (CONTRACTS_WORK, which fixtures.sh sets to its directory
   under /var/tmp and removes on exit; else /var/tmp), read back
   (`compacted_region_read`): RES the region's objects from its root,
   `r` those starting inside the region's buffer (module.cpp's region
   constructor: its size at usize field 2, the root's offset in the
   buffer at 4). */
static void bk_compact(int refs) {
    const char *dir = getenv("CONTRACTS_WORK");
    char fn[4096];
    snprintf(fn, sizeof fn, "%s/contracts-bk-XXXXXX", dir && *dir ? dir : "/var/tmp");
    int fd = mkstemp(fn);
    if (fd < 0) { fprintf(stderr, "contracts: mkstemp %s failed\n", fn); exit(1); }
    close(fd);
    lean_object *f = lean_mk_string(fn), *deps = lean_mk_empty_array();
    lean_object *root = bkg_build();
    bkg_begin(refs ? "compact.held" : "compact", root, refs);
    /* the free log kept on across the save and the read-back, so that a
       source node freed by either is reported */
    lean_object *saved = lean_compacted_region_save(f, lean_box(0), root, deps, lean_box(0), 0);
    if (!lean_io_result_is_ok(saved)) { unlink(fn); bk_ok(saved, "compacted_region_save"); }
    lean_object *rd = lean_compacted_region_read(f, deps);
    if (!lean_io_result_is_ok(rd)) { unlink(fn); bk_ok(rd, "compacted_region_read"); }
    lean_object *pr = lean_io_result_get_value(rd);
    lean_object *region = lean_ctor_get(pr, 1), *croot = lean_ctor_get(pr, 0);
    bk_rlo = (uintptr_t)croot - lean_ctor_get_usize(region, 4);
    bk_rhi = bk_rlo + lean_ctor_get_usize(region, 2);
    int live = bkg_end(croot);
    bk_rlo = bk_rhi = 0;
    /* a read-back object at a nonzero count: the region's destruction
       would free into it, so stop (the record above already fails) */
    if (!bkg_rzero) {
        fflush(stdout);
        fprintf(stderr, "contracts: bkg: a compacted object at a nonzero count\n");
        _exit(1);
    }
    lean_inc(region);
    lean_dec(rd);
    lean_dec(lean_compacted_region_free(region));
    lean_dec(saved);
    if (live) for (int i = 0; i <= refs; i++) lean_dec(root);
    lean_dec(f);
    lean_dec(deps);
    unlink(fn);
}

/* The stateful max sharing (`State.shareCommon`, sharecommon_fn, whose
   visit_string and visit_sarray allocate, sharecommon.cpp:188-211) at
   `Lean.ShareCommon.objectFactory`: it consumes its argument, so the
   fixture keeps a reference (and one more, `refs`); EXTRA the returned
   state's objects. */
static void bk_sharestate(int refs) {
    lean_object *tc = l_Lean_ShareCommon_objectFactory;
    lean_inc(tc);
    lean_object *st = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(tc);
    lean_object *root = bkg_build();
    bkg_begin(refs > 1 ? "sharestate.held" : "sharestate", root, refs);
    lean_object *p = lean_state_sharecommon(tc, st, root);
    int live = bkg_end2(lean_ctor_get(p, 0), lean_ctor_get(p, 1));
    /* `bkgstate NAME SAME`: the returned state is the populated one: a
       second call on an equal graph returns the first call's root
       (SAME 1) */
    lean_object *st2 = lean_ctor_get(p, 1);
    lean_inc(st2);
    lean_object *root2 = bkg_build();
    lean_object *p2 = lean_state_sharecommon(tc, st2, root2);
    printf("bkgstate %s %d\n", refs > 1 ? "sharestate.held" : "sharestate",
           lean_ctor_get(p2, 0) == lean_ctor_get(p, 0));
    lean_dec(p2);
    lean_dec(p);
    if (live) for (int i = 0; i < refs; i++) lean_dec(root);
}

/* The calls that need the library initialized, in a child forked at
   the start of main: compacted_region_save writes the version that
   `lean_initialize`'s library initialization sets
   (get_short_version_string, library/util.cpp:40), State.shareCommon
   needs a factory of the Lean library, and a spawned task the task
   manager; the initialization runs only before
   lean_io_mark_end_initialization (it registers options), which the
   other records run after. The child runs `lean_initialize_minimal`
   (initialize/init.cpp, in the default link's libleancpp: the `Lean`
   package's own initializers skipped but for Lean.Util.ShareCommon's),
   then these calls, its records sent through a pipe that `bk_children`
   copies into this output. A child that does not exit 0, or a pipe or
   wait failure, leaves a `bkg child ...` line, which contractcheck
   rejects. */
static int bk_fd = -1;
static pid_t bk_pid;
static void bk_fork(void) {
    int fds[2];
    if (pipe(fds) != 0) { fprintf(stderr, "contracts: pipe failed\n"); exit(1); }
    fflush(stdout);
    bk_pid = fork();
    if (bk_pid < 0) { fprintf(stderr, "contracts: fork failed\n"); exit(1); }
    if (bk_pid == 0) {
        close(fds[0]);
        if (dup2(fds[1], 1) < 0) _exit(2);
        close(fds[1]);
        lean_initialize_minimal();
        if (!lean_io_result_is_ok(initialize_Lean_Util_ShareCommon(1))) _exit(3);
        lean_io_mark_end_initialization();
        bk_compact(0);
        bk_compact(1);
        bk_sharestate(1);
        bk_sharestate(2);
        /* a spawned task: lean_set_task_header's m_cs_sz = 0 over the
           24-byte block alloc_task asks for (object.cpp:1238), on a
           worker (a manager of two, not the synchronous fallback). The
           free log stays off: the worker frees the task's closure and
           implementation concurrently, and the record is of the
           allocation alone (its FREES -, none logged); nothing writes
           `logging` while the worker runs. */
        lean_init_task_manager_using(2);
        bk_main = pthread_self();
        printf("bk kspawn - -");
        bk_epoch = blk_now();
        lean_object *t = lean_task_spawn_core(lean_alloc_closure((void *)bk_taskfn, 1, 0), 0, false);
        int fresh = blk_seq(t) > bk_epoch;
        /* its header read once the worker is done with it (lean_task_get
           waits), not while the worker may write it */
        lean_object *v = lean_task_get(t);
        bk_print(t);
        printf("@%c - - -\n", fresh ? '+' : '-');
        /* `bktask WORKER VALUE`: the closure ran on another thread
           (WORKER 1) and the task's value is its result (VALUE 1) */
        printf("bktask %d %d\n", __atomic_load_n(&bk_onworker, __ATOMIC_ACQUIRE), v == lean_box(3));
        lean_dec(t);
        fflush(stdout);
        _exit(0);
    }
    close(fds[1]);
    bk_fd = fds[0];
}
static void bk_children(void) {
    char buf[4096];
    for (;;) {
        ssize_t n = read(bk_fd, buf, sizeof buf);
        if (n > 0) { fwrite(buf, 1, (size_t)n, stdout); continue; }
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) printf("bkg child read-failed %d\n", errno);
        break;
    }
    close(bk_fd);
    int st;
    pid_t w;
    while ((w = waitpid(bk_pid, &st, 0)) < 0 && errno == EINTR) { }
    if (w != bk_pid) printf("bkg child wait-failed %d\n", errno);
    else if (!WIFEXITED(st) || WEXITSTATUS(st) != 0)
        printf("bkg child status %d.%d\n", WIFEXITED(st) ? WEXITSTATUS(st) : -1,
               WIFSIGNALED(st) ? WTERMSIG(st) : 0);
}

static void backing(void) {
    static const int rcs[] = {1, 2, -1};
    lean_object *xyz = bk_str(3, 4), *src = bk_sarr(1, 4, 4);
    for (size_t i = 0; i < sizeof rcs / sizeof rcs[0]; i++) {
        int rc = rcs[i];
        /* strings: object.cpp:1663-1811, 2130-2155 */
        BK("spush.room", bk_str(3, 8), rc, lean_string_push(A, 'x'));
        BK("spush.full", bk_str(3, 4), rc, lean_string_push(A, 'x'));
        BK("spush.wide", bk_str(3, 8), rc, lean_string_push(A, 0x10348));
        BK("spushcold", bk_str(3, 8), rc, lean_string_push_cold(A, 'y'));
        BKO1("sappend.room", bk_str(3, 16), rc, xyz, lean_string_append(A, xyz));
        BKO1("sappend.full", bk_str(3, 4), rc, xyz, lean_string_append(A, xyz));
        BK("sset.ascii", bk_str(5, 8), rc, lean_string_utf8_set(A, lean_box(1), 'Z'));
        BK("sset.wide", bk_str(5, 8), rc, lean_string_utf8_set(A, lean_box(1), 0xe9));
        BK("scopy", bk_str(3, 8), rc, lean_copy_string(A, 32));
        BK("scopynl", bk_str(3, 8), rc, lean_copy_string_nonlinear(A, 32));
        BK("stoutf8", bk_str(3, 8), rc, lean_string_to_utf8(A));
        BKB("sextract", bk_str(5, 8), rc, lean_string_utf8_extract(A, lean_box(1), lean_box(3)));
        BK("sfromutf8", bk_sarr(1, 3, 8), rc, lean_string_from_utf8_unchecked(A));
        /* scalar arrays: object.cpp:2249-2395 */
        BK("bcopy", bk_sarr(1, 3, 8), rc, lean_copy_sarray(A, 32));
        BK("bcopynl", bk_sarr(1, 3, 8), rc, lean_copy_sarray_nonlinear(A, 32));
        BK("bpush.room", bk_sarr(1, 3, 8), rc, lean_byte_array_push(A, 9));
        BK("bpush.full", bk_sarr(1, 3, 3), rc, lean_byte_array_push(A, 9));
        BK("fpush.room", bk_sarr(8, 2, 4), rc, lean_float_array_push(A, 1.5));
        BK("fpush.full", bk_sarr(8, 2, 2), rc, lean_float_array_push(A, 1.5));
        BKO1("bslice.room", bk_sarr(1, 3, 16), rc, src,
             lean_byte_array_copy_slice(src, lean_box(0), A, lean_box(3), lean_box(4), 0));
        BKO1("bslice.grow", bk_sarr(1, 3, 4), rc, src,
             lean_byte_array_copy_slice(src, lean_box(0), A, lean_box(3), lean_box(4), 0));
        BKO1("bslice.exact", bk_sarr(1, 3, 4), rc, src,
             lean_byte_array_copy_slice(src, lean_box(0), A, lean_box(3), lean_box(4), 1));
        BKO1("bslice.off", bk_sarr(1, 3, 4), rc, src,
             lean_byte_array_copy_slice(src, lean_box(9), A, lean_box(0), lean_box(4), 0));
        BK("bshrink", bk_sarr(1, 3, 8), rc, lean_byte_array_shrink(A, lean_box(1)));
        BK("bdata", bk_sarr(1, 3, 8), rc, lean_byte_array_data(A));
        BK("fdata", bk_sarr(8, 2, 4), rc, lean_float_array_data(A));
        BK("bmk", bk_arr(3, 4), rc, lean_byte_array_mk(A));
        BK("fmk", bk_floats(2), rc, lean_float_array_mk(A));
        /* arrays: object.cpp:2424-2472, lean.h:1207 */
        BK("acopy", bk_arr(3, 4), rc, lean_copy_expand_array(A, 0));
        BK("acopy.exp", bk_arr(3, 4), rc, lean_copy_expand_array(A, 1));
        BK("acopynl.exp", bk_arr(3, 4), rc, lean_copy_expand_array_nonlinear(A, 1));
        BK("apush.room", bk_arr(3, 8), rc, lean_array_push(A, lean_box(9)));
        BK("apush.full", bk_arr(3, 3), rc, lean_array_push(A, lean_box(9)));
        BK("apop", bk_arr(3, 4), rc, lean_array_pop(A));
        /* a closure's partial application: fix_args (apply.cpp:19), its
           captured string carried into the new closure */
        lean_object *cl = lean_alloc_closure((void *)bk_f3, 3, 1);
        lean_closure_set(cl, 0, bk_str(3, 4));
        BK("lapply", cl, rc, lean_apply_1(A, lean_box(2)));
    }
    /* calls without an object argument */
    BK("smk.unchecked", NULL, 1, lean_mk_string_unchecked("abc", 3, 3));
    BK("smk", NULL, 1, lean_mk_string("h\xc3\xa9llo"));
    BK("smk.bytes", NULL, 1, lean_mk_string_from_bytes("a\xff" "b", 3));
    BK("smk.list", NULL, 1, lean_string_mk(bk_list("abc")));
    BK("smk.ascii", NULL, 1, lean_mk_ascii_string_unchecked("abc"));
    BK("bmk.unchecked", NULL, 1, lean_mk_byte_array_unchecked("abc", 3));
    BK("breplicate", NULL, 1, lean_byte_array_replicate(lean_box(5), 3));
    BK("bmkempty", NULL, 1, lean_mk_empty_byte_array(lean_box(6)));
    BK("amk", NULL, 1, lean_mk_array(lean_box(5), lean_box(1)));
    BK("rmk", NULL, 1, lean_st_mk_ref(lean_box(0)));
    /* a completed task: alloc_task(v)'s 24-byte block (object.cpp:1247) */
    BK("kpure", NULL, 1, lean_task_pure(lean_box(0)));
    lean_dec(xyz);
    lean_dec(src);
    /* graphs: deep copy (io.cpp:1704-1851) and the quick max sharing
       (sharecommon.cpp:386-450, its visit_terminal reusing strings and
       scalar arrays), both borrowing the root, at its counts 1 and 2 */
    for (int refs = 0; refs <= 1; refs++) {
        lean_object *root = bkg_build();
        bkg_begin(refs ? "deepcopy.held" : "deepcopy", root, refs);
        lean_object *res = lean_runtime_deep_copy(root);
        bk_ok(res, "deep copy");
        int live = bkg_end(lean_io_result_get_value(res));
        lean_dec(res);
        if (live) for (int i = 0; i <= refs; i++) lean_dec(root);
        root = bkg_build();
        bkg_begin(refs ? "share.held" : "share", root, refs);
        lean_object *r = lean_sharecommon_quick(root);
        live = bkg_end(r);
        if (lean_is_scalar(r) || bk_live((uintptr_t)r)) lean_dec(r);
        if (live) for (int i = 0; i <= refs; i++) lean_dec(root);
    }
    bk_children();
}

int main(void) {
    bk_fork();
    lean_initialize_runtime_module();
    /* `Init` too, as every Lean program initializes it before its code
       runs: in v4.38.0-rc1 the big-number primitives are Lean code that
       reads `System.Platform.numBits`, a constant of `Init.Prelude`, and
       without it they return a big object for an `Int` of magnitude in
       [2^30, 2^31) (TRUST.md). */
    if (!lean_io_result_is_ok(initialize_Init(1))) return 1;
    lean_io_mark_end_initialization();
    /* the frame the later fixtures check (the del graphs on) */
    canary_init();
    nums();
    nums5();
    nums6();
    owned();
    applies();
    thunks();
    apchains();
    apfrees_selftest();
    static const long long base[] = {0, 1, 2, 3, -1, -2, 100, -100, INT_MAX, INT_MAX - 1,
        INT_MIN, (long long)INT_MIN + 0x10000000, (long long)INT_MIN + 0x20000000,
        (long long)INT_MIN + 0x10000, (long long)INT_MAX - 0x10000};
    static const size_t incs[] = {0, 1, 2, 0xffff, 0x10000, 0x10001, 0x20000, 0x7fffffff,
        0x80000000u, 0x123456};
    for (size_t b = 0; b < sizeof base / sizeof base[0]; b++) {
        for (int d = -1; d <= 1; d++) {
            long long c = base[b] + d;
            if (c < INT_MIN || c > INT_MAX) continue;
            for (size_t k = 0; k < sizeof incs / sizeof incs[0]; k++) {
                lean_object *o = lean_alloc_ctor(0, 0, 0);
                o->m_rc = (int)c;
                lean_inc_ref_n(o, incs[k]);
                printf("inc %lld %zx %d\n", c, incs[k], o->m_rc);
            }
            if (c != 1 && c != -1) {
                lean_object *o = lean_alloc_ctor(0, 0, 0);
                o->m_rc = (int)c;
                lean_dec_ref(o);
                printf("dec %lld %d\n", c, o->m_rc);
                lean_object *q = lean_alloc_ctor(0, 0, 0);
                q->m_rc = (int)c;
                lean_dec_ref_cold(q);
                printf("cold %lld %d\n", c, q->m_rc);
            }
        }
    }
    static const unsigned ctors[][3] = {{0, 0, 0}, {1, 1, 0}, {0, 2, 12}, {243, 3, 1},
        {7, 0, 1}, {0, 0, 1023}, {2, 255, 0}, {0, 255, 1023}, {5, 1, 7},
        {243, 255, 1023}};
    for (size_t i = 0; i < sizeof ctors / sizeof ctors[0]; i++) {
        unsigned tag = ctors[i][0], n = ctors[i][1], ssz = ctors[i][2];
        size_t sz = sizeof(lean_ctor_object) + sizeof(void *) * n + ssz;
        size_t sz1 = (sz + 7) / 8 * 8;
        /* mimalloc hands a freed block back only once the page's free
           list runs dry, so poison and free a batch, then allocate until
           one of the batch's addresses comes back (or give up). */
        enum { BATCH = 64, TRIES = 4096 };
        uintptr_t was[BATCH];  /* saved before the frees end the lifetimes */
        for (int j = 0; j < BATCH; j++) {
            lean_object *p = lean_alloc_ctor(tag, n, ssz);
            memset(p, 0xff, sz1);
            was[j] = (uintptr_t)p;
        }
        for (int j = 0; j < BATCH; j++) lean_free_small_object((lean_object *)was[j]);
        static lean_object *held[TRIES];
        int nheld = 0, reused = 0;
        lean_object *o;
        for (;;) {
            o = lean_alloc_ctor(tag, n, ssz);
            for (int j = 0; j < BATCH; j++) reused |= (uintptr_t)o == was[j];
            if (reused || nheld == TRIES) break;
            held[nheld++] = o;
        }
        printf("ctor %x %x %x ", tag, n, ssz);
        hex(o, 8);
        printf(" ");
        if (sz1 > sz) hex((char *)o + sz1 - 8, 8); else printf("-");
        printf(" %d\n", reused);
        for (int j = 0; j < nheld; j++) lean_free_small_object(held[j]);
    }
    static const unsigned smalls[] = {8, 16, 24, 1016, 1024};
    for (size_t i = 0; i < sizeof smalls / sizeof smalls[0]; i++) {
        lean_object *o = lean_alloc_small_object_core(smalls[i]);
        printf("small %x %x\n", smalls[i], o->m_cs_sz);
    }
    /* lean_alloc_object(sz) is mi_malloc plus m_cs_sz = 0. The fixture
       checks the field's value only: it cannot tell that write apart
       from mi_malloc's own, because mimalloc clears a block's first word
       (its free-list link, which covers m_cs_sz) whenever it hands the
       block out, so every mi_malloc block already reads m_cs_sz = 0. */
    static const size_t objects[] = {8, 24, 31, 100, 4096, 70000};
    for (size_t i = 0; i < sizeof objects / sizeof objects[0]; i++) {
        lean_object *o = lean_alloc_object(objects[i]);
        printf("object %zx %x\n", objects[i], o->m_cs_sz);
    }
    static const size_t scalars[] = {1, 11, 0xffffffffffffffffULL};
    for (size_t i = 0; i < sizeof scalars / sizeof scalars[0]; i++) {
        lean_inc((lean_object *)scalars[i]);
        printf("incscalar %zx\n", scalars[i]);
    }
    /* Deletions: node 0 is the root. */
    const int MT1 = -1, STICKY = INT_MIN + 0x10000000 + 5;
    { node g[] = {{'c', 1, 0, 0, {0}}}; graph("dec", g, 1); }
    { node g[] = {{'c', 1, 0, 3, {1, 2, -5}}, {'c', 2, 0, 0, {0}}, {'s', 1, 8, 0, {0}}};
      graph("dec", g, 3); }
    { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 1, 0, 1, {2}}, {'a', 1, 4, 2, {3, 3}},
                  {'t', 3, 6, 0, {0}}}; graph("dec", g, 4); }
    { node g[] = {{'a', 1, 3, 3, {1, 1, -1}}, {'c', 2, 0, 1, {2}}, {'t', 1, 10, 0, {0}}};
      graph("dec", g, 3); }
    /* a diamond: the shared node is freed after its second drop */
    { node g[] = {{'c', 1, 0, 2, {1, 2}}, {'c', 1, 0, 1, {3}}, {'c', 1, 0, 1, {3}},
                  {'c', 2, 0, 1, {4}}, {'s', 1, 3, 0, {0}}}; graph("dec", g, 5); }
    /* persistent and sticky children are untouched */
    { node g[] = {{'c', 1, 0, 2, {1, 2}}, {'c', 0, 0, 0, {0}}, {'c', STICKY, 0, 0, {0}}};
      graph("dec", g, 3); }
    /* multi-threaded counts, stored negated */
    { node g[] = {{'c', MT1, 0, 2, {1, 2}}, {'c', -3, 0, 0, {0}}, {'c', MT1, 0, 1, {3}},
                  {'a', 1, 1, 1, {-7}}}; graph("dec", g, 4); }
    { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 1, 0, 0, {0}}}; graph("cold", g, 2); }
    { node g[] = {{'a', MT1, 2, 2, {1, 2}}, {'t', -2, 4, 0, {0}}, {'s', 1, 0, 0, {0}}};
      graph("cold", g, 3); }
    /* a cycle the drop does not free: node 1 and 2 refer to each other */
    { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 2, 0, 1, {2}}, {'c', 1, 0, 1, {1}}};
      graph("dec", g, 3); }
    /* Copies: the argument shared (counts 2, -2, 0), exclusive (1) and
       multi-threaded with one reference (-1, freed after the copy). */
    static const int crc[] = {2, -2, 0, 1, MT1};
    for (size_t i = 0; i < sizeof crc / sizeof crc[0]; i++) {
        copy('s', 'c', crc[i], 0, 5, 9);
        copy('s', 'c', crc[i], 1, 8, 8);
        copy('s', 'e', crc[i], 0, 6, 0);
        copy('t', 'c', crc[i], 0, 6, 11);
        copy('t', 'c', crc[i], 1, 5, 5);
        copy('t', 'e', crc[i], 0, 7, 0);
    }
    static const int arc[] = {2, -2, 0, 1, MT1};
    static const long long els[] = {1, -3, 1, 2};
    for (size_t i = 0; i < sizeof arc / sizeof arc[0]; i++) {
        carray('c', arc[i], 0, 4, 0, els, 4, 0);
        carray('c', arc[i], 1, 4, 1, els, 3, 0);
        carray('c', arc[i], 0, 0, 1, els, 0, 0);
        carray('e', arc[i], 0, 5, 0, els, 4, 0);
    }
    /* A final multi-threaded copy whose repeated element starts just
       above LEAN_RC_STICKY_DROP: its increments enter the sticky band and
       the deletion's drops leave it there, so the count tells this path
       apart from a move of the references without increments or drops. */
    carray('c', MT1, 0, 6, 0, els, 4, LEAN_RC_STICKY_DROP + 1);
    carray('e', MT1, 0, 6, 0, els, 4, LEAN_RC_STICKY_DROP + 1);
    /* Markings (milestone 5). lean_mark_mt stops at a shared or persistent
       count, freezes an overflowed count and one whose negation would
       reach LEAN_RC_STICKY_DROP; lean_mark_persistent walks through
       multi-threaded and sticky counts and stops at a persistent one. */
    {
        const int SD = INT_MIN + 0x20000000, ST = INT_MIN + 0x10000, STK = INT_MIN + 0x10000000;
        { node g[] = {{'c', 1, 0, 3, {1, 2, -5}}, {'c', 2, 0, 0, {0}}, {'s', 1, 8, 0, {0}}};
          mark("mt", g, 3); }
        { node g[] = {{'c', 1, 0, 1, {1}}, {'c', -3, 0, 1, {2}}, {'c', 1, 0, 0, {0}}}; mark("mt", g, 3); }
        { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 0, 0, 1, {2}}, {'c', 1, 0, 0, {0}}}; mark("mt", g, 3); }
        { node g[] = {{'c', -SD, 0, 1, {1}}, {'c', -SD - 1, 0, 0, {0}}}; mark("mt", g, 2); }
        { node g[] = {{'c', INT_MAX, 0, 0, {0}}}; mark("mt", g, 1); }
        { node g[] = {{'c', ST, 0, 1, {1}}, {'c', INT_MIN + 5, 0, 0, {0}}}; mark("mt", g, 2); }
        { node g[] = {{'c', ST + 1, 0, 1, {1}}, {'c', 1, 0, 0, {0}}}; mark("mt", g, 2); }
        { node g[] = {{'c', -2, 0, 1, {1}}, {'c', 1, 0, 0, {0}}}; mark("mt", g, 2); }
        { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 2, 0, 1, {0}}}; mark("mt", g, 2); }
        { node g[] = {{'c', 1, 0, 2, {1, 2}}, {'c', 1, 0, 1, {3}}, {'c', 1, 0, 1, {3}},
                      {'c', 2, 0, 0, {0}}}; mark("mt", g, 4); }
        { node g[] = {{'a', 1, 4, 3, {1, 1, -3}}, {'t', 2, 6, 0, {0}}}; mark("mt", g, 2); }
        { node g[] = {{'c', 1, 0, 3, {1, 2, 3}}, {'c', -2, 0, 1, {4}}, {'c', 0, 0, 1, {5}},
                      {'c', STK, 0, 0, {0}}, {'c', 3, 0, 0, {0}}, {'c', 1, 0, 0, {0}}};
          mark("per", g, 6); }
        { node g[] = {{'c', 0, 0, 1, {1}}, {'c', 1, 0, 0, {0}}}; mark("per", g, 2); }
        { node g[] = {{'c', 1, 0, 1, {1}}, {'c', -1, 0, 1, {0}}}; mark("per", g, 2); }
        { node g[] = {{'a', -1, 2, 2, {1, 2}}, {'s', 1, 4, 0, {0}}, {'t', 1, 6, 0, {0}}};
          mark("per", g, 3); }
        /* through a closure's captures, a thunk's slots (each null or
           not), a ref's value (taken or not) and a completed task's value */
        { node g[] = {{'l', 1, 0, 2, {1, -7}}, {'h', 1, 0, 2, {2, 3}}, {'c', 1, 0, 0, {0}},
                      {'l', 1, 0, 1, {4}}, {'c', 1, 0, 0, {0}}};
          mark("mt", g, 5); }
        { node g[] = {{'c', 1, 0, 3, {1, 2, 3}}, {'h', 1, 0, 2, {NUL, 4}}, {'h', 1, 0, 2, {5, NUL}},
                      {'r', 1, 0, 1, {NUL}}, {'l', 1, 0, 0, {0}}, {'c', 2, 0, 0, {0}}};
          mark("mt", g, 6); }
        { node g[] = {{'r', 1, 0, 1, {1}}, {'k', 1, 0, 1, {2}}, {'c', 1, 0, 1, {3}},
                      {'c', -2, 0, 0, {0}}};
          mark("mt", g, 4); }
        { node g[] = {{'k', -1, 0, 1, {1}}, {'h', 1, 0, 2, {2, 3}}, {'r', 1, 0, 1, {4}},
                      {'l', -3, 0, 1, {4}}, {'c', 1, 0, 0, {0}}};
          mark("per", g, 5); }
    }
    /* Markings past the worklist's 16 inline slots (milestone 5): the
       worklist grows (operator new[] of 8 * 2cap bytes) and the contract
       still describes the counts; each growth, failed, aborts. */
    {
        static node g[MAXN];
        /* a constructor of 40 fields: 20 to one child, 20 scalars (two
           growths), and of 16 and 17 scalar fields (none, and one) */
        for (int c = 0; c < 2; c++) {
            g[0] = cnode(1, 40, -5); for (int j = 0; j < 20; j++) g[0].f[2 * j] = 1;
            g[1] = cnode(c ? -2 : 20, 0, 0);
            bigmark(c ? "per" : "mt", g, 2);
        }
        g[0] = cnode(1, 16, -3); bigmark("mt", g, 1);
        g[0] = cnode(1, 17, -3); bigmark("mt", g, 1); bigmark("per", g, 1);
        /* an array of 70 distinct children (three growths), some shared */
        g[0] = (node){'a', 1, 72, 70, {0}};
        for (int j = 0; j < 70; j++) { g[0].f[j] = j + 1; g[j + 1] = cnode(j % 7 == 0 ? -1 : 1, 0, 0); }
        bigmark("mt", g, 71); bigmark("per", g, 71);
        /* a chain of 40 constructors, each [scalar, next]: the scalars
           pile up below the walk (two growths); and a chain of 70 through
           closures (three) */
        for (int j = 0; j < 40; j++) { g[j] = cnode(1, j < 39 ? 2 : 1, -9); if (j < 39) g[j].f[1] = j + 1; }
        bigmark("mt", g, 40); bigmark("per", g, 40);
        for (int j = 0; j < 70; j++) {
            g[j] = (node){'l', j % 2 ? 1 : 2, 0, j < 69 ? 2 : 1, {-9}};
            if (j < 69) g[j].f[1] = j + 1;
        }
        bigmark("mt", g, 70);
        /* the push order: a constructor [empty, sixteen scalars] grows
           (the sixteen are pushed onto the empty one, which is popped
           last), [sixteen scalars, empty] does not; a thunk pushes
           m_closure before m_value, so m_value of sixteen scalars and an
           empty m_closure grows, the slots swapped do not, and a null
           m_closure pushes nothing */
        g[1] = cnode(1, 0, 0); g[2] = cnode(1, 16, -3);
        g[0] = (node){'c', 1, 0, 2, {1, 2}}; bigmark("mt", g, 3);
        g[0] = (node){'c', 1, 0, 2, {2, 1}}; bigmark("mt", g, 3);
        /* likewise an array's elements and a closure's captures, pushed
           first to last */
        g[0] = (node){'a', 1, 2, 2, {1, 2}}; bigmark("mt", g, 3); bigmark("per", g, 3);
        g[0] = (node){'a', 1, 2, 2, {2, 1}}; bigmark("mt", g, 3);
        g[0] = (node){'l', 1, 0, 2, {1, 2}}; bigmark("mt", g, 3); bigmark("per", g, 3);
        g[0] = (node){'l', 1, 0, 2, {2, 1}}; bigmark("mt", g, 3);
        g[0] = (node){'h', 1, 0, 2, {2, 1}}; bigmark("mt", g, 3); bigmark("per", g, 3);
        g[0] = (node){'h', 1, 0, 2, {1, 2}}; bigmark("mt", g, 3);
        g[0] = (node){'h', 1, 0, 2, {2, NUL}}; bigmark("mt", g, 3);
        g[2] = cnode(1, 17, -3);
        g[0] = (node){'h', 1, 0, 2, {2, NUL}}; bigmark("mt", g, 3);
        g[0] = (node){'r', 1, 0, 1, {2}}; bigmark("mt", g, 3);
        g[0] = (node){'k', 1, 0, 1, {2}}; bigmark("mt", g, 3);
        /* the grown worklist reused, and entries pushed then skipped: two
           constructor children of 17 references each to a persistent
           leaf (count 0), pushed before their counts are read and popped
           without marking; the first grows the worklist (one request),
           the second fits in it (no second) */
        g[1] = cnode(1, 17, 3); g[2] = cnode(1, 17, 3); g[3] = cnode(0, 0, 0);
        g[0] = (node){'c', 1, 0, 2, {1, 2}}; bigmark("mt", g, 4); bigmark("per", g, 4);
        g[1] = cnode(1, 0, 0);
        /* a shared child stops lean_mark_mt before its 17 fields, not
           lean_mark_persistent */
        g[2] = cnode(-1, 17, -3); g[0] = (node){'c', 1, 0, 2, {1, 2}};
        bigmark("mt", g, 3); bigmark("per", g, 3);
        /* the push order among three children, seen only by a failure:
           a root [1, 2, 3], the children 1 and 2 of sixteen scalars each
           and 3 empty. The walk writes 0, 3, then 2, whose pushes grow
           the worklist; a walk that pushed 2 before 1 would write 1
           there instead. The two walks' requests and final heaps agree. */
        g[1] = cnode(1, 16, -3); g[2] = cnode(1, 16, -3); g[3] = cnode(1, 0, 0);
        g[0] = (node){'c', 1, 0, 3, {1, 2, 3}}; bigmark("mt", g, 4); bigmark("per", g, 4);
        g[0] = (node){'a', 1, 3, 3, {1, 2, 3}}; bigmark("mt", g, 4); bigmark("per", g, 4);
        g[0] = (node){'l', 1, 0, 3, {1, 2, 3}}; bigmark("mt", g, 4); bigmark("per", g, 4);
        /* a reset before a growth: the count, frozen at LEAN_RC_STICKY,
           is written before the pushes, so a caught failure at the 17th
           shows it; likewise an overflowed count and INT_MAX */
        g[0] = cnode(0x60000000, 17, -3); bigmark("mt", g, 1);
        g[0] = cnode(INT_MAX, 17, -3); bigmark("mt", g, 1);
        g[0] = cnode(INT_MIN + 0x10000, 17, -3); bigmark("mt", g, 1);
    }
    /* The resets: lean_mark_mt freezes a single-threaded count of
       -LEAN_RC_STICKY_DROP (0x60000000) or more at LEAN_RC_STICKY, and an
       overflowed one; one below is negated. */
    {
        static const int rs[] = {0x5fffffff, 0x60000000, 0x60000001, 0x70000000, 0x70000001, INT_MAX,
            INT_MIN, INT_MIN + 1, INT_MIN + 0x10000};
        for (size_t i = 0; i < sizeof rs / sizeof rs[0]; i++) {
            node g[] = {{'c', rs[i], 0, 1, {1}}, {'c', rs[i], 0, 0, {0}}};
            mark("mt", g, 2);
        }
    }
    /* Drops on graphs lean_mark_mt has shared: the root's final drop
       frees what only it reaches, through lean_dec_ref's and
       lean_dec_ref_cold's multi-threaded paths; a child another
       reference keeps (multi-threaded before the marking, which stops
       there, or taken after it) survives with its count decremented; a
       root with a further reference only loses one, its children's
       counts unchanged; a child the marking froze at the sticky band
       keeps its count. */
    {
        const int SD = INT_MIN + 0x20000000;
        { node g[] = {{'c', 1, 0, 2, {1, 2}}, {'c', 1, 0, 1, {3}}, {'a', 1, 2, 1, {3}},
                      {'s', 2, 8, 0, {0}}};
          markdrop("dec", g, 4, -1, 0); markdrop("cold", g, 4, -1, 0); }
        { node g[] = {{'c', 1, 0, 2, {1, 2}}, {'c', -2, 0, 0, {0}}, {'t', 1, 6, 0, {0}}};
          markdrop("dec", g, 3, -1, 0); }
        { node g[] = {{'c', 1, 0, 2, {1, 2}}, {'c', 1, 0, 0, {0}}, {'c', 1, 0, 0, {0}}};
          markdrop("dec", g, 3, 2, 1); markdrop("cold", g, 3, 2, 2); }
        { node g[] = {{'c', 1, 0, 1, {1}}, {'c', 1, 0, 0, {0}}};
          markdrop("dec", g, 2, 0, 1); markdrop("cold", g, 2, 0, 1); }
        { node g[] = {{'c', 1, 0, 1, {1}}, {'c', -SD, 0, 0, {0}}};
          markdrop("dec", g, 2, -1, 0); }
    }
    /* lean_free_object of each contracted kind */
    static const struct { char k; unsigned n; } fo[] = {{'c', 0}, {'c', 3}, {'a', 0}, {'a', 5},
        {'s', 7}, {'s', 16}, {'t', 4}, {'t', 9}};
    for (size_t i = 0; i < sizeof fo / sizeof fo[0]; i++) {
        /* a constructor of n fields, or an empty array, or a byte array or
           string of capacity n (at least 3, for "hi" and its NUL) */
        lean_object *o = mk(fo[i].k, fo[i].k == 'c' ? fo[i].n : 0, fo[i].k == 'c' ? 0 : fo[i].n);
        if (fo[i].k == 'c')
            for (unsigned j = 0; j < fo[i].n; j++) lean_ctor_set(o, j, lean_box(j));
        uintptr_t oa = (uintptr_t)o;
        nlog = 0; logging = 1;
        lean_free_object(o);
        logging = 0;
        printf("fobj %c %x", fo[i].k, fo[i].n);
        frees(&oa, 1);
        printf("\n");
    }
    mallocs();
    static const size_t fsz[] = {8, 24, 100, 1024, 4096, 70000};
    for (size_t i = 0; i < sizeof fsz / sizeof fsz[0]; i++) { mifree('f', fsz[i]); mifree('s', fsz[i]); }
    heartbeat(1);
    heartbeat(1000);
    static const char *panics[] = {"oom", "overflow", "internal", "mulchecked", "addchecked",
        "allocobject"};
    for (size_t i = 0; i < sizeof panics / sizeof panics[0]; i++) panic1(panics[i]);
    for (size_t b = 0; b < sizeof base / sizeof base[0]; b++)
        for (int d = -1; d <= 1; d++) {
            long long c = base[b] + d;
            if (c >= INT_MIN && c <= INT_MAX) incobj((int)c);
        }
    static const char modes[] = {'1', '2', 'm', 'p'};
    for (int task = 0; task <= 1; task++)
        for (size_t m = 0; m < sizeof modes; m++) {
            getcompleted(task, 's', modes[m]);
            getcompleted(task, 't', modes[m]);
        }
    rcruns();
    backing();
    return 0;
}
