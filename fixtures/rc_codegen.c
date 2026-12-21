/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/* The lean.h reference-count functions, one per C function, for
   scripts/rc-codegen-check.sh. It compiles this file against the pinned
   lean.h and against the same header with docs/upstream/relaxed-rc.md's
   patch (every m_rc access a relaxed atomic), and compares the m_rc
   accesses of each function (scripts/rc_codegen.py). Each function takes
   its object pointer as its first argument and reaches no memory at
   displacements 0-3 of a register other than Lean objects' headers. */
#include <lean/lean.h>

/* lean.h:393-442, the accessors */
int f_get_rc(lean_object *o) { return lean_internal_get_rc(o); }
void f_set_rc(lean_object *o, int rc) { lean_internal_set_rc(o, rc); }
void f_add_rc(lean_object *o, int n) { lean_internal_add_rc(o, n); }
void f_sub_rc(lean_object *o, int n) { lean_internal_sub_rc(o, n); }

/* lean.h:646-697, the predicates */
bool f_is_mt(lean_object *o) { return lean_is_mt(o); }
bool f_is_st(lean_object *o) { return lean_is_st(o); }
bool f_is_persistent(lean_object *o) { return lean_is_persistent(o); }
bool f_has_rc(lean_object *o) { return lean_has_rc(o); }
bool f_is_unstuck_mt(lean_object *o) { return lean_is_unstuck_mt(o); }
bool f_is_never_freed(lean_object *o) { return lean_is_never_freed(o); }

/* lean.h:721-819, the increments, decrements and exclusivity tests */
void f_inc(lean_object *o) { lean_inc_ref(o); }
void f_inc_n(lean_object *o) { lean_inc_ref_n(o, 5); }
void f_inc_n_var(lean_object *o, size_t n) { lean_inc_ref_n(o, n); }
void f_dec(lean_object *o) { lean_dec_ref(o); }
void f_inc_obj(lean_object *o) { lean_inc(o); }
void f_inc_obj_n(lean_object *o, size_t n) { lean_inc_n(o, n); }
void f_dec_obj(lean_object *o) { lean_dec(o); }
bool f_excl(lean_object *o) { return lean_is_exclusive(o); }
uint8_t f_excl_obj(lean_object *o) { return lean_is_exclusive_obj(o); }
bool f_shared(lean_object *o) { return lean_is_shared(o); }

/* lean.h:890, a constructor's release: lean_is_exclusive, then either
   lean_dec of the children or lean_dec_ref */
void f_dec_known(lean_object *o) { lean_dec_ref_known(o, 2); }

/* lean.h:834-853, header initialisation of a fresh object */
void f_set_st_header(lean_object *o) { lean_set_st_header(o, 3, 2); }
void f_set_non_heap_header(lean_object *o) { lean_set_non_heap_header(o, 16, 3, 2); }

/* The loop shape v4.38.0-rc1's LEAN_ASSUME (lean.h:1301) and
   lean_unaligned_uint64 (lean.h:1385-1390) are written for
   (relaxed-rc.md, *Codegen comparison*, loop.c). */
lean_object *f_fill64(lean_object *a, size_t n, uint64_t v) {
  for (size_t i = 0; i < n; i++) a = lean_byte_array_uset_uint64_le(a, 8*i, v + i);
  return a;
}
lean_object *f_fill8(lean_object *a, size_t n) {
  for (size_t i = 0; i < n; i++) a = lean_byte_array_uset(a, i, (uint8_t)i);
  return a;
}
