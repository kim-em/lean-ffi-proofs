/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The closure fixtures' driver (the operation rules' third stage): applies closures that
the pinned compiler built from fixtures/Closures.lean, through the
`lean_apply_*` call sites it emitted there, and logs every call of a
closure's code (the function a closure points to, which
scripts/closures.py wraps in `lom_enter` and `lom_exit`) for
`closurecheck` to check against the operation rules (`CallRules.lean`).

Output, one record per line, numbers in hex:
  fixture NAME          the start of a fixture (the driver's)
  call FN               a call of the code FN, from the runtime
  arg W                 its argument words, in order
  keep A                an object the driver holds a reference to, which
                        it keeps across the fixtures (each is tracked)
  obj A SIZE SSZ BYTES  each object the arguments and the kept objects
                        reach at the call, as fixtures/dump.c prints one
                        (SSZ the scalar-area size of a constructor, 0:
                        one with a scalar area is not supported)
  reserved A N BYTES    the block of an exclusive closure the runtime
                        over-applies (apply_oversat), retired during the
                        call and freed after it: its N bytes, live (not
                        freed yet) at the call; tracked like an object
  snap                  the tracked bytes now: then a `mem A BYTES` for
                        each object above (its bytes as on its `obj`
                        line) and each block allocated since (all its
                        bytes)
  op inc A N            lean_inc_ref_n(A, N) (lean_inc, lean_inc_ref and
                        lean_inc_n of a pointer included)
  op dec A              lean_dec_ref(A) (and lean_dec, and
                        lean_dec_ref_known), logged before it
                        runs; then an `op freed P N` for each block the
                        allocator frees inside it (N the size passed to
                        mi_free_size, or `-` for mi_free)
  op free A             lean_del_object(A), logged before it runs; then
                        the `op freed` of each block freed
  op alloc P N SSZ      lean_alloc_ctor (SSZ its scalar size) or
                        lean_alloc_closure (SSZ 0) of a block of N bytes at
                        P, the one allocation the allocator made for it
  op store A OFF V K    lean_ctor_set (K ctor) or lean_closure_set (K
                        closure) into A of the value V, in the 8-byte slot
                        at offset OFF
  op tag A T            lean_ctor_set_tag of A to T (its byte at offset 7)
  op hidden alloc P N | op hidden free P   an allocation or free inside
                        the call that no operation above accounts for
                        (the trace stops after a free)
  panic                 lean_panic_fn or lean_panic_fn_borrowed was called
                        (with a tagged-scalar default); a terminal one is
                        followed by a snap at the process's exit
  op panic alloc P N | op panic free P   an allocation or free by the
                        runtime while it reports the panic
  op panic returned     the panic returned its default
  end oom R N           the allocator's failure of a request of N bytes,
                        inside a traced allocation helper requesting R
                        (`oom K`: the K-th allocation of the traced
                        calls): the runtime's own check of the null
                        result calls lean_internal_panic_out_of_memory
  ret R                 the call returned R
  released A N          after the call, the runtime freed the reserved
                        block at A with the size N
An `op inc`, `op dec`, `op free` or `op alloc` has a snap right before
and right after it (the `op freed` records in between); `panic`, `end`
and `ret` one right before.

Usage: closures run | closures oom K | closures panic | closures panic-returns.
*/
#include <lean/lean.h>
#include <lean/mimalloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

lean_object *initialize_Closures(uint8_t builtin);
void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);

lean_object *lom_mk_id(lean_object *);
lean_object *lom_mk_pair(lean_object *);
lean_object *lom_mk_scal(lean_object *);
lean_object *lom_mk_const(lean_object *);
lean_object *lom_mk_two(lean_object *);
lean_object *lom_mk_sel(lean_object *);
lean_object *lom_mk_panic(lean_object *);
lean_object *lom_call_s(lean_object *, lean_object *);
lean_object *lom_call_p(lean_object *, lean_object *);
lean_object *lom_call_n(lean_object *, lean_object *);
lean_object *lom_call_k(lean_object *, lean_object *);
lean_object *lom_call_under(lean_object *, lean_object *);
lean_object *lom_call_over(lean_object *, lean_object *, lean_object *);
lean_object *lom_mk_nest(lean_object *);
lean_object *lom_call_q(lean_object *, lean_object *);
lean_object *lom_mk_len(lean_object *);
lean_object *lom_mk_swap(lean_object *);
lean_object *lom_mk_snd(lean_object *);
lean_object *lom_mk_flip(lean_object *);
lean_object *lom_mk_del(lean_object *);
lean_object *lom_call_l(lean_object *, lean_object *);
lean_object *lom_call_w(lean_object *, lean_object *);
lean_object *lom_call_e(lean_object *, lean_object *);
lean_object *lom_call_d(lean_object *, lean_object *, lean_object *);
lean_object *lom_mk_known(lean_object *);
lean_object *lom_call_o(lean_object *, lean_object *, lean_object *);

int lom_depth = 0;
int lom_inner = 0;
/* inside a traced drop or lean_del_object */
int lom_in_drop = 0;
/* the call's trace has stopped (a free of something it may track) */
static int stopped = 0;
/* inside lean_panic_fn */
static int panicking = 0;
static long oom_at = 0, allocs = 0;
/* the allocation the traced helper is making is to fail, and the size the
   helper requests */
static int oom_now = 0;
static size_t oom_req = 0;
/* An exclusive closure the driver over-applies next (`reserve`), and the
   one whose block is reserved for the current call until the runtime
   frees it (`reserved`), with its size; freed early: the runtime freed
   the next one before the call. */
static lean_object *reserve_next = NULL, *reserved = NULL;
static size_t reserved_n = 0;
static int reserve_freed = 0;
/* the allocations made inside a traced allocation helper */
static int inner_n = 0;
static size_t inner_p = 0, inner_sz = 0;

/* The objects the driver keeps a reference to. */
#define MAXK 64
static lean_object *keep[MAXK];
static int nkeep = 0;

/* The tracked regions of the current call: its entry objects (obj 1)
   and the blocks allocated since (obj 0). */
#define MAXR 1024
static size_t reg_a[MAXR], reg_n[MAXR];
static int reg_obj[MAXR], nreg = 0;

static void add_region(size_t a, size_t n, int obj) {
    if (nreg == MAXR) { fprintf(stderr, "closures: too many regions\n"); exit(2); }
    reg_a[nreg] = a; reg_n[nreg] = n; reg_obj[nreg] = obj; nreg++;
}

static int tracing(void) { return lom_depth > 0 && !stopped; }

/* A freed block is no longer tracked. */
static void remove_region(size_t a) {
    for (int i = 0; i < nreg; i++)
        if (reg_a[i] == a) {
            for (int k = i + 1; k < nreg; k++) { reg_a[k - 1] = reg_a[k]; reg_n[k - 1] = reg_n[k]; reg_obj[k - 1] = reg_obj[k]; }
            nreg--; return;
        }
}

/* An object's bytes as fixtures/dump.c prints them. */
static void print_obj_bytes(lean_object *o, size_t n) {
    unsigned char *p = (unsigned char *)o;
    for (size_t i = 0; i < n; i++) {
        if (lean_is_closure(o) && i >= 20 && i < 24) printf("--");
        else printf("%02x", p[i]);
    }
}

static void print_region(int i) {
    printf("mem %zx ", reg_a[i]);
    if (reg_obj[i]) print_obj_bytes((lean_object *)reg_a[i], reg_n[i]);
    else for (size_t k = 0; k < reg_n[i]; k++) printf("%02x", ((unsigned char *)reg_a[i])[k]);
    printf("\n");
}

void lom_snap(void) {
    if (!tracing()) return;
    printf("snap\n");
    for (int i = 0; i < nreg; i++) print_region(i);
}

/* Stop the call's trace: what it tracks may be gone. */
static void stop(void) { stopped = 1; fflush(stdout); }

static void entry_obj(lean_object *o) {
    if (lean_is_scalar(o)) return;
    for (int i = 0; i < nreg; i++) if (reg_a[i] == (size_t)o) return;
    size_t sz = lean_object_byte_size(o), dsz = lean_object_data_byte_size(o);
    if (dsz > sz) dsz = sz;
    if (lean_is_ctor(o) && o->m_cs_sz != sizeof(lean_ctor_object) + sizeof(void *) * lean_ctor_num_objs(o)) {
        /* its scalar-area size is not determined by its bytes */
        fprintf(stderr, "closures: a constructor with a scalar area is not supported\n"); exit(2);
    }
    add_region((size_t)o, dsz, 1);
    printf("obj %zx %zx 0 ", (size_t)o, sz);
    print_obj_bytes(o, dsz);
    printf("\n");
    if (lean_is_ctor(o)) {
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) entry_obj(lean_ctor_get(o, i));
    } else if (lean_is_closure(o)) {
        for (unsigned i = 0; i < lean_closure_num_fixed(o); i++) entry_obj(lean_closure_get(o, i));
    } else if (lean_is_array(o)) {
        for (size_t i = 0; i < lean_array_size(o); i++) entry_obj(lean_array_get_core(o, i));
    } else if (lean_is_thunk(o) || lean_is_ref(o) || lean_is_task(o)) {
        fprintf(stderr, "closures: a thunk, ref or task argument is not supported\n"); exit(2);
    }
}

void lom_enter(const char *fn, int n, lean_object **args) {
    if (lom_depth++ > 0) return;
    nreg = 0; stopped = 0;
    printf("call %s\n", fn);
    for (int i = 0; i < n; i++) printf("arg %zx\n", (size_t)args[i]);
    for (int i = 0; i < nkeep; i++) printf("keep %zx\n", (size_t)keep[i]);
    for (int i = 0; i < n; i++) entry_obj(args[i]);
    for (int i = 0; i < nkeep; i++) entry_obj(keep[i]);
    if (reserved) { fprintf(stderr, "closures: a call before the reserved block was freed\n"); exit(2); }
    if (reserve_next) {
        /* live: not freed, still the exclusive closure the driver made */
        lean_object *f = reserve_next;
        if (reserve_freed) { fprintf(stderr, "closures: the reserved closure was freed before the call\n"); exit(2); }
        if (!lean_is_closure(f) || f->m_rc != 1) { fprintf(stderr, "closures: the reserved closure is not exclusive\n"); exit(2); }
        reserved = f; reserved_n = lean_object_byte_size(f); reserve_next = NULL;
        add_region((size_t)f, reserved_n, 1);
        printf("reserved %zx %zx ", (size_t)f, reserved_n);
        print_obj_bytes(f, reserved_n);
        printf("\n");
    }
}

void lom_exit(lean_object *r) {
    if (--lom_depth > 0) return;
    if (!stopped) {
        printf("snap\n");
        for (int i = 0; i < nreg; i++) print_region(i);
        printf("ret %zx\n", (size_t)r);
    }
    nreg = 0; stopped = 0;
    fflush(stdout);
}

void lom_op_inc(lean_object *o, size_t n) {
    if (!tracing()) return;
    printf("op inc %zx %zx\n", (size_t)o, n); lom_snap();
}

void lom_op_dec(lean_object *o) {
    if (!tracing()) return;
    printf("op dec %zx\n", (size_t)o);
}

void lom_op_free(lean_object *o) {
    if (!tracing()) return;
    printf("op free %zx\n", (size_t)o);
}

void lom_alloc_check(size_t n) {
    if (!tracing()) return;
    /* the allocator is to fail this allocation (the wrappers below) */
    if (++allocs == oom_at) { oom_now = 1; oom_req = n; }
    inner_n = 0;
}

void lom_op_alloc(lean_object *o, size_t n, unsigned ssz) {
    if (!tracing()) return;
    /* the allocator made exactly this block for the helper */
    if (inner_n != 1 || inner_p != (size_t)o || inner_sz != n) {
        printf("op hidden alloc %zx %zx\n", (size_t)o, n); stop(); return;
    }
    add_region((size_t)o, n, 0);
    printf("op alloc %zx %zx %x\n", (size_t)o, n, ssz); lom_snap();
}

void lom_op_store(lean_object *o, size_t off, lean_object *v, const char *kind) {
    if (!tracing()) return;
    printf("op store %zx %zx %zx %s\n", (size_t)o, off, (size_t)v, kind);
}

void lom_op_tag(lean_object *o, unsigned tag) {
    if (!tracing()) return;
    printf("op tag %zx %x\n", (size_t)o, tag);
}

void lom_op_unsupported(const char *what) {
    if (!tracing()) return;
    printf("op hidden %s\n", what); stop();
}

void lom_op_panic(void) {
    if (!tracing()) return;
    printf("panic\n"); fflush(stdout);
    panicking = 1;
}

/* At the exit a terminal panic makes (lean_io_exit): the tracked bytes
   then. lean_internal_panic_out_of_memory leaves through _exit, so an
   out-of-memory end has none. */
static void at_exit(void) {
    if (panicking && tracing()) { lom_snap(); fflush(stdout); }
}

void lom_op_panic_returned(void) {
    panicking = 0;
    if (!tracing()) return;
    printf("op panic returned\n"); stop();
}

/* The shim's wrappers (fixtures/closures_shim.h). */
/* Each wrapper calls the helper the emitted code named (lean.h's), with
   a snapshot before and after: a pointer's count change is logged as
   the operation the helper stands for, and the snapshots show what the
   helper did. */
void lom_inc_ref_n(lean_object *o, size_t n) {
    lom_snap(); lean_inc_ref_n(o, n); lom_op_inc(o, n);
}
void lom_inc_ref(lean_object *o) { lom_snap(); lean_inc_ref(o); lom_op_inc(o, 1); }
void lom_inc_n(lean_object *o, size_t n) {
    if (lean_is_scalar(o)) { lean_inc_n(o, n); return; }
    lom_snap(); lean_inc_n(o, n); lom_op_inc(o, n);
}
void lom_inc(lean_object *o) {
    if (lean_is_scalar(o)) { lean_inc(o); return; }
    lom_snap(); lean_inc(o); lom_op_inc(o, 1);
}
/* A drop is logged before the helper runs: the objects it frees, as the
   allocator sees them, are listed after it (note_free). */
void lom_dec_ref(lean_object *o) {
    lom_snap(); lom_op_dec(o);
    lom_in_drop = 1; lean_dec_ref(o); lom_in_drop = 0;
    lom_snap();
}
void lom_dec(lean_object *o) {
    if (lean_is_scalar(o)) { lean_dec(o); return; }
    lom_dec_ref(o);
}
/* lean_dec_ref_known(o, objs), of a constructor with objs fields: a drop
   too (exclusive: its fields dropped and its block freed, as a deletion
   does; shared: lean_dec_ref), logged as one; the order of the frees
   inside it is not recorded. */
void lom_dec_ref_known(lean_object *o, unsigned objs) {
    lom_snap(); lom_op_dec(o);
    lom_in_drop = 1; lean_dec_ref_known(o, objs); lom_in_drop = 0;
    lom_snap();
}
/* lean_del_object: the free of a constructor the code holds exclusively
   (a reset object it does not reuse), its fields left to the code. */
void lom_del_object(lean_object *o) {
    if (lean_is_scalar(o)) { lean_del_object(o); return; }
    lom_snap(); lom_op_free(o);
    lom_in_drop = 1; lean_del_object(o); lom_in_drop = 0;
    lom_snap();
}
lean_object *lom_alloc_ctor(unsigned tag, unsigned num_objs, unsigned ssz) {
    lom_snap();
    size_t n = lean_align(sizeof(lean_ctor_object) + sizeof(void *) * num_objs + ssz, LEAN_OBJECT_SIZE_DELTA);
    lom_alloc_check(n);
    lom_inner = 1;
    lean_object *o = lean_alloc_ctor(tag, num_objs, ssz);
    lom_inner = 0;
    lom_op_alloc(o, n, ssz);
    return o;
}
lean_object *lom_alloc_closure(void *fun, unsigned arity, unsigned num_fixed) {
    lom_snap();
    size_t n = sizeof(lean_closure_object) + sizeof(void *) * num_fixed;
    lom_alloc_check(n);
    lom_inner = 1;
    lean_object *o = lean_alloc_closure(fun, arity, num_fixed);
    lom_inner = 0;
    lom_op_alloc(o, n, 0);
    return o;
}
/* A panic's default must be a tagged scalar: the runtime would retain
   (lean_panic_fn_borrowed) or drop a heap default untraced. */
lean_object *lom_panic_fn(lean_object *d, lean_object *msg) {
    lom_snap();
    if (!lean_is_scalar(d)) lom_op_unsupported("panic with a heap default");
    lom_op_panic(); lean_object *r = lean_panic_fn(d, msg); lom_op_panic_returned(); return r;
}
lean_object *lom_panic_fn_borrowed(lean_object *d, lean_object *msg) {
    lom_snap();
    if (!lean_is_scalar(d)) lom_op_unsupported("panic with a heap default");
    lom_op_panic(); lean_object *r = lean_panic_fn_borrowed(d, msg); lom_op_panic_returned(); return r;
}
/* A store, with the offset of the slot it writes (a constructor's
   fields after its 8-byte header, a closure's after its 24), the value
   and the helper's kind. */
void lom_ctor_set(lean_object *o, unsigned i, lean_object *v) {
    lom_op_store(o, sizeof(lean_ctor_object) + sizeof(void *) * i, v, "ctor"); lean_ctor_set(o, i, v);
}
/* A constructor's tag, the byte at offset 7, set in place. */
void lom_ctor_set_tag(lean_object *o, uint8_t tag) {
    lom_op_tag(o, tag); lean_ctor_set_tag(o, tag);
}
void lom_closure_set(lean_object *o, unsigned i, lean_object *v) {
    lom_op_store(o, sizeof(lean_closure_object) + sizeof(void *) * i, v, "closure"); lean_closure_set(o, i, v);
}

/* A literal `Nat`: an `unsigned` is at most 2^32 - 1, below
   LEAN_MAX_SMALL_NAT, so lean_usize_to_nat boxes it (its big path, which
   allocates, is not taken; outside the emitted C it is not a symbol the
   codes reach). */
_Static_assert(sizeof(unsigned) == 4 && LEAN_MAX_SMALL_NAT >= 0xffffffffu, "small literals");
lean_object *lom_unsigned_to_nat(unsigned n) { return lean_unsigned_to_nat(n); }

/* The allocator, as the link sees it (-Wl,--wrap): an allocation inside
   a traced allocation helper is recorded for `lom_op_alloc` to match,
   any other allocation or free inside a traced call is logged, and the
   reserved block's free after its call is logged.

   In `oom K`, the K-th traced allocation fails where the runtime
   receives the allocator's result. lean_alloc_object's mi_malloc is
   reached through the link, and its wrapper returns null. A small
   object's allocation (lean_alloc_small_object_core) is made inside
   mimalloc's translation unit, from the thread's cached theap
   (lean_g_tls, the runtime's thread-local, whose layout is
   runtime/alloc_tls.h's): the wrapper points that cache at the theap of
   a heap confined to an exclusive arena, filled until it returns null
   for the request's size, so that the runtime's own allocation returns
   null to its own check. Neither path patches the runtime. */
void *__real_lean_alloc_small_object_core(unsigned sz);
void *__real_mi_malloc(size_t n);
void __real_mi_free(void *p);
void __real_mi_free_size(void *p, size_t n);
typedef struct { uint64_t heartbeat; mi_theap_t *theap; } lom_runtime_tls;
extern __thread lom_runtime_tls lean_g_tls;
static mi_theap_t *full_theap = NULL;
static void prepare_oom(void) {
    mi_arena_id_t id;
    if (mi_reserve_os_memory_ex(mi_arena_min_size(), false, false, true, &id) != 0) {
        fprintf(stderr, "closures: cannot reserve an arena\n"); exit(2);
    }
    full_theap = mi_heap_theap(mi_heap_new_in_arena(id));
}
static void note_alloc(void *p, size_t n) {
    if (!tracing()) return;
    if (lom_inner) { inner_n++; inner_p = (size_t)p; inner_sz = n; return; }
    printf("op %s alloc %zx %zx\n", panicking ? "panic" : "hidden", (size_t)p, n);
}
static void note_free(void *p, int sized, size_t n) {
    if (p == (void *)reserve_next) reserve_freed = 1;
    if (p == (void *)reserved && lom_depth == 0) {
        if (sized) printf("released %zx %zx\n", (size_t)p, n); else printf("released %zx -\n", (size_t)p);
        reserved = NULL; return;
    }
    if (!tracing()) return;
    if (lom_in_drop) {
        if (sized) printf("op freed %zx %zx\n", (size_t)p, n); else printf("op freed %zx -\n", (size_t)p);
        remove_region((size_t)p); return;
    }
    printf("op %s free %zx\n", panicking ? "panic" : "hidden", (size_t)p);
    if (!panicking) stop();
}
void *__wrap_lean_alloc_small_object_core(unsigned sz) {
    if (oom_now && lom_inner && tracing()) {
        /* the confined theap now refuses this size: the loop ends at the
           null it returns, the refusal logged */
        while (mi_theap_malloc_small(full_theap, sz)) {}
        printf("end oom %zx %x\n", oom_req, sz); fflush(stdout);
        lean_g_tls.theap = full_theap;
        __real_lean_alloc_small_object_core(sz);
        /* the runtime's check did not end the process */
        fprintf(stderr, "closures: the small-object allocator returned after a refusal\n"); exit(2);
    }
    void *p = __real_lean_alloc_small_object_core(sz); note_alloc(p, sz); return p;
}
void *__wrap_mi_malloc(size_t n) {
    if (oom_now && lom_inner && tracing()) {
        printf("end oom %zx %zx\n", oom_req, n); fflush(stdout); return NULL;
    }
    void *p = __real_mi_malloc(n); note_alloc(p, n); return p;
}
void __wrap_mi_free(void *p) { note_free(p, 0, 0); __real_mi_free(p); }
void __wrap_mi_free_size(void *p, size_t n) { note_free(p, 1, n); __real_mi_free_size(p, n); }

/* A string the driver keeps one reference to, so that no traced drop
   frees it; each call tracks it. The driver passes others (`own`) and
   drops every result, so that a count at a call's entry is the kept
   reference and what the application passes. */
static lean_object *str(const char *s) {
    lean_object *o = lean_mk_string(s);
    if (nkeep == MAXK) { fprintf(stderr, "closures: too many kept objects\n"); exit(2); }
    keep[nkeep++] = o;
    return o;
}
static lean_object *own(lean_object *o) { lean_inc(o); return o; }
/* An object the driver holds a reference to already, tracked from now. */
static void keep_obj(lean_object *o) {
    if (nkeep == MAXK) { fprintf(stderr, "closures: too many kept objects\n"); exit(2); }
    keep[nkeep++] = o;
}

static void fixture(const char *name) { printf("fixture %s\n", name); }
/* The next call over-applies f, exclusive: apply_oversat reserves its block. */
static lean_object *reserve(lean_object *f) { reserve_next = f; reserve_freed = 0; return f; }
/* Objects the driver builds and hands over whole: no kept reference. */
static lean_object *ctor(unsigned tag, unsigned n, lean_object *x, lean_object *y) {
    lean_object *o = lean_alloc_ctor(tag, n, 0);
    lean_ctor_set(o, 0, x);
    if (n > 1) lean_ctor_set(o, 1, y);
    return o;
}
static void drop(lean_object *r) { lean_dec(r); }

/* The fixtures. Each rests on the pinned `lean -c` for its code, on the
   tracer (the shim's wrappers, the snapshots, the allocator's link-time
   wrappers) for what is logged, and on the path of apply.cpp
   (v4.38.0-rc1) that calls it, which is outside the call and not
   checked:
     identity      lean_apply_1 of a static closure (no release)
     alloc, nest   lean_apply_1 saturation; the code's constructors
                   through lean_alloc_small_object_core
     scalar_capture, heap_capture_exclusive   saturation of an exclusive
                   closure: fix_args, the closure freed, its captures
                   passed on
     heap_capture_shared   saturation of a shared closure: the captures
                   incremented, the closure dropped
     under         lean_apply_1 under-application (lean_alloc_closure in
                   apply.cpp), then saturation
     over, over_other   lean_apply_2 through apply_oversat: curry's first
                   call with the closure's block reserved (claim C5), its
                   lean_free_object after, then lean_apply_1 of the result;
                   the code's closure through lean_alloc_object
     panic_returns the panic branch not taken
     chain_freed, known_*   lean_apply_1/_2 saturation of a static closure;
                   the drop through lean_dec_ref_cold's deletion, or
                   lean_dec_ref_known's field drops and
                   lean_free_small_object (claim F1)
     write_exclusive, write_shared, drop_moved, set_tag, free
                   saturation of a static closure; the compiler's
                   reset/reuse (ExpandResetReuse) in the code: the
                   lean_is_exclusive test, lean_ctor_set and
                   lean_ctor_set_tag on the reused object, lean_del_object
                   (claims F2 to F4)
   and, in main, oom (claim C4: mimalloc's arena API and lean_g_tls),
   panic_returns_default (lean_panic_fn_borrowed returning) and panic
   (lean_set_exit_on_panic, lean_panic_fn's exit). */
static void run(void) {
    lean_object *s = str("hello"), *a = str("first"), *b = str("second"), *c = str("captured");
    lean_object *e = str(""), *msg = str("boom");
    lean_object *f;

    fixture("identity"); /* a static closure of no captures, through lean_apply_1 */
    drop(lom_call_s(lom_mk_id(lean_box(0)), own(s)));

    fixture("alloc"); /* allocates its result, a pair of the argument twice */
    drop(lom_call_p(lom_mk_pair(lean_box(0)), own(s)));

    fixture("scalar_capture"); /* a tagged-scalar capture */
    drop(lom_call_n(lom_mk_scal(lean_box(7)), own(s)));

    fixture("heap_capture_exclusive"); /* the closure freed, its capture passed on */
    drop(lom_call_p(lom_mk_const(own(c)), own(s)));

    fixture("heap_capture_shared"); /* the capture incremented, the closure dropped */
    f = lom_mk_const(own(c)); lean_inc(f); keep_obj(f);
    drop(lom_call_p(f, own(s)));

    fixture("under"); /* lean_apply_1 of a closure missing two, then saturation */
    f = lom_call_under(lom_mk_two(lean_box(0)), own(a));
    drop(lom_call_p(f, own(b)));

    fixture("over"); /* lean_apply_2 of a closure missing one: two calls */
    drop(lom_call_over(reserve(lom_mk_sel(own(c))), own(a), own(b)));

    fixture("over_other"); /* the other branch: the empty capture dropped */
    drop(lom_call_over(reserve(lom_mk_sel(own(e))), own(a), own(b)));

    fixture("nest"); /* two allocations, the first published into the second */
    drop(lom_call_q(lom_mk_nest(lean_box(0)), own(s)));

    fixture("panic_returns"); /* no panic: the message dropped */
    drop(lom_call_k(lom_mk_panic(own(msg)), lean_box(5)));

    /* the list [fresh, s, s], its cells and its first element exclusive:
       dropping it frees them, the deletion's worklist recursing down the
       chain, and leaves s with two references fewer */
    fixture("chain_freed");
    drop(lom_call_l(lom_mk_len(lean_box(0)),
        ctor(1, 2, lean_mk_string("dropped"), ctor(1, 2, own(s), ctor(1, 2, own(s), lean_box(0))))));

    fixture("write_exclusive"); /* the pair reused in place, its fields swapped */
    drop(lom_call_w(lom_mk_swap(lean_box(0)), ctor(0, 2, own(a), own(b))));

    fixture("write_shared"); /* the pair shared: a fresh one, the old dropped */
    f = ctor(0, 2, own(a), own(b)); lean_inc(f); keep_obj(f);
    drop(lom_call_w(lom_mk_swap(lean_box(0)), f));

    /* the pair reused, its second field dropped first (freeing an
       exclusive string) and then set to the first */
    fixture("drop_moved");
    drop(lom_call_w(lom_mk_snd(lean_box(0)), ctor(0, 2, own(s), lean_mk_string("unused"))));

    fixture("set_tag"); /* Sum.inl reused as Sum.inr: its tag set in place */
    drop(lom_call_e(lom_mk_flip(lean_box(0)), ctor(0, 1, own(a), NULL)));

    /* the reset pair not reused (its first field empty): freed by
       lean_del_object, its fields then dropped, the other pair returned */
    fixture("free");
    drop(lom_call_d(lom_mk_del(lean_box(0)), ctor(0, 2, own(a), own(b)), ctor(0, 2, own(e), own(b))));

    /* lean_dec_ref_known of `some v`: exclusive, it frees the option and
       its fresh string; exclusive with a shared field, it frees the
       option and leaves s one reference fewer; shared, a drop that does
       not free */
    fixture("known_freed");
    drop(lom_call_o(lom_mk_known(lean_box(0)), own(e), ctor(1, 1, lean_mk_string("dropped"), NULL)));
    fixture("known_survivor");
    drop(lom_call_o(lom_mk_known(lean_box(0)), own(e), ctor(1, 1, own(s), NULL)));
    fixture("known_shared");
    f = ctor(1, 1, own(s), NULL); lean_inc(f); keep_obj(f);
    drop(lom_call_o(lom_mk_known(lean_box(0)), own(e), f));
}

int main(int argc, char **argv) {
    atexit(at_exit);
    lean_initialize_runtime_module();
    lean_object *res = initialize_Closures(1);
    if (lean_io_result_is_error(res)) { fprintf(stderr, "closures: initialization failed\n"); return 2; }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
    if (argc == 2 && !strcmp(argv[1], "run")) { run(); return 0; }
    if (argc == 3 && !strcmp(argv[1], "oom")) {
        oom_at = strtol(argv[2], NULL, 10);
        prepare_oom();
        lean_object *c = str("captured"), *a = str("first"), *b = str("second"), *s = str("hello");
        /* the first traced allocation: the closure l_clSel returns,
           through lean_alloc_object and mi_malloc, with the over-applied
           closure's block reserved; the second: nest's second
           constructor, after its first */
        fixture("oom");
        if (oom_at == 1) lom_call_over(reserve(lom_mk_sel(own(c))), own(a), own(b));
        else lom_call_q(lom_mk_nest(lean_box(0)), own(s));
        fprintf(stderr, "closures: the failed allocation did not end the process\n");
        return 2;
    }
    if (argc == 2 && !strcmp(argv[1], "panic-returns")) {
        /* a panic that returns its default (without LEAN_ABORT_ON_PANIC):
           lean_panic_fn_borrowed formats its message inside the call, an
           allocation the replay rejects */
        fixture("panic_returns_default");
        lom_call_k(lom_mk_panic(own(str("boom"))), lean_box(0));
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "panic")) {
        /* a terminal panic: lean_panic_fn exits through lean_io_exit */
        lean_set_exit_on_panic(true);
        fixture("panic");
        lom_call_k(lom_mk_panic(own(str("boom"))), lean_box(0));
        fprintf(stderr, "closures: the panic did not end the process\n");
        return 2;
    }
    fprintf(stderr, "usage: closures run | closures oom K | closures panic | closures panic-returns\n");
    return 2;
}
