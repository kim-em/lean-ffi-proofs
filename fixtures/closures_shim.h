/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The tracing shim of the closure fixtures (decision 26 b′, stage 3).
scripts/closures.sh includes it in the C that `lean -c` emits for
fixtures/Closures.lean, right after `lean.h`, so that the emitted code's
calls of the count and allocation functions go through the wrappers
below, which log each as an operation of the traced call (`lom_depth`
above 0) with a snapshot of the tracked bytes before and after
(fixtures/closures.c), and every store into an object's slots
(`lean_ctor_set`, `lean_closure_set`), which must be into a block the
call allocated and has not published. scripts/closures.py checks that
the code calls no other `lean_` function than these and a list of ones
without heap effects; some that would be a mistake are also renamed
here to undeclared functions, so that the compilation fails
(-Werror=implicit-function-declaration). The runtime's own allocations
and frees during a traced call are logged by closures.c's link-time
wrappers, and an allocation by a traced helper must be exactly the one
it reports.
*/
#ifndef LOM_CLOSURES_SHIM_H
#define LOM_CLOSURES_SHIM_H
#include <stddef.h>

extern int lom_depth;
extern int lom_inner;
void lom_snap(void);
void lom_op_inc(lean_object *o, size_t n);
void lom_op_dec(lean_object *o, int frees);
void lom_alloc_check(size_t n);
void lom_op_alloc(lean_object *o, size_t n, unsigned ssz);
void lom_op_panic(void);
void lom_op_panic_returned(void);
void lom_op_store(lean_object *o, size_t off);
void lom_op_unsupported(const char *what);

/* Each wrapper calls the helper the emitted code named (lean.h's), with
   a snapshot before and after: a pointer's count change is logged as
   the operation the helper stands for, and the snapshots show what the
   helper did. */
static inline void lom_inc_ref_n(lean_object *o, size_t n) {
    lom_snap(); lean_inc_ref_n(o, n); lom_op_inc(o, n);
}
static inline void lom_inc_ref(lean_object *o) { lom_snap(); lean_inc_ref(o); lom_op_inc(o, 1); }
static inline void lom_inc_n(lean_object *o, size_t n) {
    if (lean_is_scalar(o)) { lean_inc_n(o, n); return; }
    lom_snap(); lean_inc_n(o, n); lom_op_inc(o, n);
}
static inline void lom_inc(lean_object *o) {
    if (lean_is_scalar(o)) { lean_inc(o); return; }
    lom_snap(); lean_inc(o); lom_op_inc(o, 1);
}
static inline void lom_dec_ref(lean_object *o) {
    lom_snap();
    int frees = o->m_rc == 1;
    /* the operation is logged first: a freeing drop's object is gone after */
    if (frees) lom_op_dec(o, 1);
    lean_dec_ref(o);
    if (!frees) lom_op_dec(o, 0);
}
static inline void lom_dec(lean_object *o) {
    if (lean_is_scalar(o)) { lean_dec(o); return; }
    lom_snap();
    int frees = o->m_rc == 1;
    if (frees) lom_op_dec(o, 1);
    lean_dec(o);
    if (!frees) lom_op_dec(o, 0);
}
static inline lean_object *lom_alloc_ctor(unsigned tag, unsigned num_objs, unsigned ssz) {
    lom_snap();
    size_t n = lean_align(sizeof(lean_ctor_object) + sizeof(void *) * num_objs + ssz, LEAN_OBJECT_SIZE_DELTA);
    lom_alloc_check(n);
    lom_inner = 1;
    lean_object *o = lean_alloc_ctor(tag, num_objs, ssz);
    lom_inner = 0;
    lom_op_alloc(o, n, ssz);
    return o;
}
static inline lean_object *lom_alloc_closure(void *fun, unsigned arity, unsigned num_fixed) {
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
static inline lean_object *lom_panic_fn(lean_object *d, lean_object *msg) {
    lom_snap();
    if (!lean_is_scalar(d)) lom_op_unsupported("panic with a heap default");
    lom_op_panic(); lean_object *r = lean_panic_fn(d, msg); lom_op_panic_returned(); return r;
}
static inline lean_object *lom_panic_fn_borrowed(lean_object *d, lean_object *msg) {
    lom_snap();
    if (!lean_is_scalar(d)) lom_op_unsupported("panic with a heap default");
    lom_op_panic(); lean_object *r = lean_panic_fn_borrowed(d, msg); lom_op_panic_returned(); return r;
}
/* A store, with the offset of the slot it writes (a constructor's
   fields after its 8-byte header, a closure's after its 24). */
static inline void lom_ctor_set(lean_object *o, unsigned i, lean_object *v) {
    lom_op_store(o, sizeof(lean_ctor_object) + sizeof(void *) * i); lean_ctor_set(o, i, v);
}
static inline void lom_closure_set(lean_object *o, unsigned i, lean_object *v) {
    lom_op_store(o, sizeof(lean_closure_object) + sizeof(void *) * i); lean_closure_set(o, i, v);
}

#define lean_inc_ref_n lom_inc_ref_n
#define lean_inc_ref lom_inc_ref
#define lean_inc_n lom_inc_n
#define lean_inc lom_inc
#define lean_dec_ref lom_dec_ref
#define lean_dec lom_dec
#define lean_alloc_ctor lom_alloc_ctor
#define lean_alloc_closure lom_alloc_closure
#define lean_panic_fn lom_panic_fn
#define lean_panic_fn_borrowed lom_panic_fn_borrowed
#define lean_ctor_set lom_ctor_set
#define lean_closure_set lom_closure_set

/* Not traced: their use in the fixtures' C is a compilation error. */
#define lean_dec_ref_cold lom_untraced_dec_ref_cold
#define lean_del_object lom_untraced_del_object
#define lean_dec_ref_known lom_untraced_dec_ref_known
#define lean_ctor_release lom_untraced_ctor_release
#define lean_free_object lom_untraced_free_object
#define lean_free_small_object lom_untraced_free_small_object
#define lean_alloc_small_object lom_untraced_alloc_small_object
#define lean_alloc_ctor_memory lom_untraced_alloc_ctor_memory
#define lean_alloc_object lom_untraced_alloc_object
#define lean_mark_persistent lom_untraced_mark_persistent
#define lean_mark_mt lom_untraced_mark_mt
#define lean_ctor_set_tag lom_untraced_ctor_set_tag
#define lean_is_exclusive lom_untraced_is_exclusive
#define lean_is_exclusive_obj lom_untraced_is_exclusive_obj
#endif
