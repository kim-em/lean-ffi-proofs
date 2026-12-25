/*
The tracing shim of the closure fixtures (the operation rules' third stage).
scripts/closures.sh includes it in the C that `lean -c` emits for
fixtures/Closures.lean, right after `lean.h`, so that the emitted code's
calls of the count, allocation, store and panic helpers go to the
wrappers fixtures/closures.c defines, which log each as an operation of
the traced call (`lom_depth` above 0) with a snapshot of the tracked
bytes before and after, and every store into an object's slots
(`lean_ctor_set`, `lean_closure_set`, `lean_ctor_set_tag`), into a
block the call allocated and has not published or an object it holds
exclusively (a reused constructor), and the free of a reset constructor
the code does not reuse (`lean_del_object`); `lean_dec_ref_known` is
logged as a drop. The wrappers are compiled outside
the emitted C, so in its object each is an undefined symbol, and
scripts/closures.sh's symbol check (claim C1) sees every other function
the codes reach. The runtime's own allocations and frees during a traced
call are logged by closures.c's link-time wrappers, and an allocation by
a traced helper must be exactly the one it reports.
*/
#ifndef LOM_CLOSURES_SHIM_H
#define LOM_CLOSURES_SHIM_H
#include <stddef.h>

void lom_inc_ref_n(lean_object *o, size_t n);
void lom_inc_ref(lean_object *o);
void lom_inc_n(lean_object *o, size_t n);
void lom_inc(lean_object *o);
void lom_dec_ref(lean_object *o);
void lom_dec(lean_object *o);
lean_object *lom_alloc_ctor(unsigned tag, unsigned num_objs, unsigned ssz);
lean_object *lom_alloc_closure(void *fun, unsigned arity, unsigned num_fixed);
lean_object *lom_panic_fn(lean_object *d, lean_object *msg);
lean_object *lom_panic_fn_borrowed(lean_object *d, lean_object *msg);
void lom_ctor_set(lean_object *o, unsigned i, lean_object *v);
void lom_ctor_set_tag(lean_object *o, uint8_t tag);
void lom_del_object(lean_object *o);
void lom_dec_ref_known(lean_object *o, unsigned objs);
void lom_closure_set(lean_object *o, unsigned i, lean_object *v);
lean_object *lom_unsigned_to_nat(unsigned n);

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
#define lean_ctor_set_tag lom_ctor_set_tag
#define lean_del_object lom_del_object
#define lean_dec_ref_known lom_dec_ref_known
#define lean_unsigned_to_nat lom_unsigned_to_nat
#endif
