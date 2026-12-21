/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The closure fixtures (decision 26 b′, stage 3): applies closures that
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
  snap                  the tracked bytes now: then a `mem A BYTES` for
                        each object above (its bytes as on its `obj`
                        line) and each block allocated since (all its
                        bytes)
  op inc A N            lean_inc_ref_n(A, N) (lean_inc, lean_inc_ref and
                        lean_inc_n of a pointer included)
  op dec A              lean_dec_ref(A) (and lean_dec), not freeing
  op dec A free         lean_dec_ref(A) of a count of 1 (the trace stops)
  op alloc P N SSZ      lean_alloc_ctor (SSZ its scalar size) or
                        lean_alloc_closure (SSZ 0) of a block of N bytes at
                        P, the one allocation the allocator made for it
  op store A OFF        lean_ctor_set or lean_closure_set into A, of the
                        8-byte slot at offset OFF
  op hidden alloc P N | op hidden free P   an allocation or free inside
                        the call that no operation above accounts for
                        (the trace stops after a free)
  panic                 lean_panic_fn or lean_panic_fn_borrowed was called
                        (with a tagged-scalar default); a terminal one is
                        followed by a snap at the process's exit
  op panic alloc P N | op panic free P   an allocation or free by the
                        runtime while it reports the panic
  op panic returned     the panic returned its default
  end oom N             the simulated failure of an allocation of N bytes
                        (`oom K`: the K-th allocation of the traced calls),
                        before lean_internal_panic_out_of_memory
  ret R                 the call returned R
An `op inc`, `op dec` or `op alloc` has a snap right before and right
after it; `panic`, `end` and `ret` one right before.

Usage: closures run | closures oom K | closures panic | closures panic-returns.
*/
#include <lean/lean.h>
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

int lom_depth = 0;
int lom_inner = 0;
/* the call's trace has stopped (a free of something it may track) */
static int stopped = 0;
/* inside lean_panic_fn */
static int panicking = 0;
static long oom_at = 0, allocs = 0;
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

void lom_op_dec(lean_object *o, int frees) {
    if (!tracing()) return;
    if (frees) { printf("op dec %zx free\n", (size_t)o); stop(); return; }
    printf("op dec %zx\n", (size_t)o); lom_snap();
}

void lom_alloc_check(size_t n) {
    if (!tracing()) return;
    if (++allocs == oom_at) {
        /* the failure is the harness's, before the allocation: what the
           allocator's own failure path does is not exercised */
        printf("end oom %zx\n", n); fflush(stdout);
        lean_internal_panic_out_of_memory();
    }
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

void lom_op_store(lean_object *o, size_t off) {
    if (!tracing()) return;
    printf("op store %zx %zx\n", (size_t)o, off);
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

/* The allocator, as the link sees it (-Wl,--wrap): an allocation inside
   a traced allocation helper is recorded for `lom_op_alloc` to match,
   any other allocation or free inside a traced call is logged. */
void *__real_lean_alloc_small_object_core(unsigned sz);
void *__real_mi_malloc(size_t n);
void __real_mi_free(void *p);
void __real_mi_free_size(void *p, size_t n);
static void note_alloc(void *p, size_t n) {
    if (!tracing()) return;
    if (lom_inner) { inner_n++; inner_p = (size_t)p; inner_sz = n; return; }
    printf("op %s alloc %zx %zx\n", panicking ? "panic" : "hidden", (size_t)p, n);
}
static void note_free(void *p) {
    if (!tracing()) return;
    printf("op %s free %zx\n", panicking ? "panic" : "hidden", (size_t)p);
    if (!panicking) stop();
}
void *__wrap_lean_alloc_small_object_core(unsigned sz) {
    void *p = __real_lean_alloc_small_object_core(sz); note_alloc(p, sz); return p;
}
void *__wrap_mi_malloc(size_t n) { void *p = __real_mi_malloc(n); note_alloc(p, n); return p; }
void __wrap_mi_free(void *p) { note_free(p); __real_mi_free(p); }
void __wrap_mi_free_size(void *p, size_t n) { note_free(p); __real_mi_free_size(p, n); }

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
static void drop(lean_object *r) { lean_dec(r); }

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
    drop(lom_call_over(lom_mk_sel(own(c)), own(a), own(b)));

    fixture("over_other"); /* the other branch: the empty capture dropped */
    drop(lom_call_over(lom_mk_sel(own(e)), own(a), own(b)));

    fixture("panic_returns"); /* no panic: the message dropped */
    drop(lom_call_k(lom_mk_panic(own(msg)), lean_box(5)));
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
        lean_object *c = str("captured"), *s = str("hello");
        fixture("oom");
        lom_call_p(lom_mk_const(own(c)), own(s));
        fprintf(stderr, "closures: the simulated failure did not end the process\n");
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
