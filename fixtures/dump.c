/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The fixture dumper (PLAN.md, *Testing*): builds Lean values with the
pinned runtime's own constructors, and prints the bytes of every object
reachable from each, for `FixtureCheck` to decode against `Encodes` and
`LeanRepr`.

Output, one record per line, numbers in hex:
  fixture NAME ROOT
  obj ADDR SIZE SCALARS BYTES
  fn NAME ADDR         (the address of a C function a closure points to)
  abi DIR T INDEX KIND BITS   (a scalar passed unboxed, below)
where SIZE is `lean_object_byte_size` (the extent), SCALARS the
scalar-area size of a constructor (0 otherwise), and BYTES the salient
bytes from ADDR (`lean_object_data_byte_size`: unused capacity, which may
be uninitialized, is not read). For a constructor this program built,
SCALARS is the size it asked for; for one Lean's compiled code built, it
is the size `note_scalars` recorded, or else `m_cs_sz` less the header
and object fields, which is exact for word-sized scalar areas and too
large otherwise (so it can only make a check fail).

Three sources of objects: this program's calls to the runtime's
constructors; Lean's compiled code (`Values.lean`), including closed
terms the compiler emits as static objects; and objects read back from a
compacted region (`lean_compacted_region_save`/`_read`, as `.olean`
files are), whose `m_rc` is 0.
*/
#include <lean/lean.h>
#include <stddef.h>
/* SSZ_*: the derived types' scalar-area sizes (scripts/fixtures.sh). */
#include "derived_sizes.h"
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <errno.h>

lean_object *initialize_Values(uint8_t builtin);
lean_object *lean_compacted_region_save(b_lean_obj_arg fname, b_lean_obj_arg key,
    b_lean_obj_arg data, b_lean_obj_arg deps, lean_obj_arg prev, uint8_t allow_closures);
lean_object *lean_compacted_region_read(b_lean_obj_arg fname, b_lean_obj_arg deps);
lean_object *l_Lean_Name_mkStr1(lean_obj_arg s);
/* Initializes the runtime and the `Lean` library the compactor is in. */
void lean_initialize(void);
lean_object *lean_fx_num_bits(lean_object *);
lean_object *lean_fx_opt_str(lean_object *);
lean_object *lean_fx_list_lit(lean_object *);
lean_object *lean_fx_prod_lit(lean_object *);
lean_object *lean_fx_sum_lit(lean_object *);
lean_object *lean_fx_except_lit(lean_object *);
lean_object *lean_fx_arr_lit(lean_object *);
lean_object *lean_fx_u64_lit(lean_object *);
lean_object *lean_fx_list(lean_object *);
lean_object *lean_fx_opt(lean_object *);
lean_object *lean_fx_u64(lean_object *);
lean_object *lean_fx_float(lean_object *);
lean_object *lean_fx_bytes(lean_object *);
lean_object *lean_fx_str(lean_object *);
lean_object *lean_fx_arr(lean_object *);
lean_object *lean_fx_closure(lean_object *);
lean_object *lean_st_mk_ref(lean_object *);
lean_object *lean_st_ref_take(b_lean_obj_arg);
lean_object *lean_fx_u16(lean_object *);
lean_object *lean_fx_u32(lean_object *);
lean_object *lean_fx_i8(lean_object *);
lean_object *lean_fx_i16(lean_object *);
lean_object *lean_fx_i32(lean_object *);
lean_object *lean_fx_i64(lean_object *);
lean_object *lean_fx_isize(lean_object *);
lean_object *lean_fx_usize(lean_object *);
lean_object *lean_fx_f32(lean_object *);
lean_object *lean_fx_char(lean_object *);
lean_object *lean_fx_bool(lean_object *);
lean_object *lean_fx_thunk(lean_object *);
lean_object *lean_fx_rec(lean_object *);
lean_object *lean_fx_shapes(lean_object *);
lean_object *lean_fx_colors(lean_object *);
uint8_t lean_fx_color(lean_object *);
uint64_t lean_fx_meters_raw(lean_object *);
lean_object *lean_fx_meters(lean_object *);
lean_object *lean_fx_tree(lean_object *);
lean_object *lean_fx_shape_lit(lean_object *);
lean_object *lean_fx_bignat(lean_object *);
lean_object *lean_fx_bigint(lean_object *);
lean_object *lean_fx_bignat_list(lean_object *);
lean_object *lean_fx_task(lean_object *);
/* `BaseIO`, `EIO` and `IO` exports: no world argument. */
size_t lean_fx_base_usize(size_t);
uint64_t lean_fx_base_u64(lean_object *);
lean_object *lean_fx_base_opt(lean_object *);
lean_object *lean_fx_eio(lean_object *);
lean_object *lean_fx_io_u64(lean_object *);
lean_object *lean_fx_io_noarg(void);
/* `IO.Error` values built by Lean's code, and a failing `IO` action. */
lean_object *lean_fx_io_errs(lean_object *);
lean_object *lean_fx_io_missing(lean_object *);
lean_object *lean_cstr_to_nat(char const *);
lean_object *lean_fx_scalars(lean_object *);

/* The layout this package assumes for a closure and a task (Layout.offFun ...,
   OpaqueKind.slots). */
_Static_assert(offsetof(lean_closure_object, m_fun) == 8, "m_fun");
_Static_assert(offsetof(lean_closure_object, m_arity) == 16, "m_arity");
_Static_assert(offsetof(lean_closure_object, m_num_fixed) == 18, "m_num_fixed");
_Static_assert(offsetof(lean_closure_object, m_objs) == 24, "m_objs");
_Static_assert(offsetof(lean_task_object, m_value) == 8, "task m_value");
_Static_assert(offsetof(lean_task_object, m_imp) == 16, "task m_imp");
_Static_assert(sizeof(lean_task_object) == 24, "task size");

/* Scalar-area sizes of the constructors built here. */
#define MAXOBJS 4096
static lean_object *ss_obj[MAXOBJS];
static unsigned ss_size[MAXOBJS];
static int ss_n = 0;

static lean_object *ctor(unsigned tag, unsigned nobjs, unsigned ssz) {
    lean_object *o = lean_alloc_ctor(tag, nobjs, ssz);
    if (ss_n < MAXOBJS) { ss_obj[ss_n] = o; ss_size[ss_n] = ssz; ss_n++; }
    return o;
}
/* Records the scalar-area size of a constructor built elsewhere. */
static void note_scalars(lean_object *o, unsigned ssz) {
    if (ss_n < MAXOBJS) { ss_obj[ss_n] = o; ss_size[ss_n] = ssz; ss_n++; }
}
/* The scalar-area sizes (`8 * usize + ssize`) of the derived types'
   constructors in Values.lean, from derived_sizes.h, which
   scripts/fixtures.sh writes after checking each against the
   allocations in the C that `lean -c` emits for the builder. */
static void note_shape(lean_object *o) {
    static const unsigned ssz[] = {0, SSZ_SHAPE_CIRCLE, SSZ_SHAPE_RECT, SSZ_SHAPE_BIG};
    if (!lean_is_scalar(o)) note_scalars(o, ssz[lean_ptr_tag(o)]);
}
static void note_shapes(lean_object *l) {
    for (; !lean_is_scalar(l); l = lean_ctor_get(l, 1)) note_shape(lean_ctor_get(l, 0));
}
static void note_tree(lean_object *t) {
    if (lean_ptr_tag(t) == 0) { note_scalars(t, SSZ_TREE_LEAF); return; } /* leaf */
    note_scalars(t, SSZ_TREE_NODE); /* node */
    note_tree(lean_ctor_get(t, 0)); note_tree(lean_ctor_get(t, 1));
}
/* An `IO.Error` (LeanObjectModel.Repr.IOError): a constructor with an
   errno code has a 4-byte scalar area (its UInt32), `userError` none;
   `unexpectedEof` is `lean_box(17)`. The sizes are from derived_sizes.h,
   checked against the allocations in Values.c's `lean_fx_io_errs`;
   scripts/fixtures.sh checks the C of the runtime's constructor functions
   (`lean_mk_io_*`, from the toolchain's Init/System/IOError.lean) and
   tests/LeanObjectModelTests/IOError.lean their IR against the same
   layouts.
   A filename `some f` is an `Option` without scalars. */
static void note_ioerr(lean_object *e) {
    if (lean_is_scalar(e)) return;
    if (lean_ptr_tag(e) == 18) { note_scalars(e, SSZ_IOERR_USER); return; }
    note_scalars(e, lean_ctor_num_objs(e) == 2 ? SSZ_IOERR_FILE : SSZ_IOERR_CODE);
}
static unsigned scalar_size(lean_object *o) {
    for (int i = 0; i < ss_n; i++) if (ss_obj[i] == o) return ss_size[i];
    unsigned fixed = sizeof(lean_ctor_object) + sizeof(void *) * lean_ctor_num_objs(o);
    return o->m_cs_sz > fixed ? o->m_cs_sz - fixed : 0;
}

static lean_object *seen[MAXOBJS];
static int seen_n;

static void dump_obj(lean_object *o) {
    if (lean_is_scalar(o)) return;
    for (int i = 0; i < seen_n; i++) if (seen[i] == o) return;
    seen[seen_n++] = o;
    size_t sz = lean_object_byte_size(o), dsz = lean_object_data_byte_size(o);
    /* A spawned task's m_cs_sz is 0, which lean_object_byte_size returns
       under mimalloc (lean_small_object_size); its block is the struct,
       which lean_alloc_small_object(sizeof(lean_task_object)) allocated. */
    if (lean_is_task(o) && o->m_cs_sz == 0) sz = dsz = sizeof(lean_task_object);
    unsigned char *p = (unsigned char *)o;
    printf("obj %zx %zx %x ", (size_t)o, sz, lean_is_ctor(o) ? scalar_size(o) : 0);
    for (size_t i = 0; i < dsz && i < sz; i++) {
        /* lean_alloc_closure leaves the padding after m_num_fixed unset */
        if (lean_is_closure(o) && i >= 20 && i < 24) printf("--");
        else printf("%02x", p[i]);
    }
    printf("\n");
    if (lean_is_ctor(o)) {
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) dump_obj(lean_ctor_get(o, i));
    } else if (lean_is_array(o)) {
        for (size_t i = 0; i < lean_array_size(o); i++) dump_obj(lean_array_get_core(o, i));
    } else if (lean_is_closure(o)) {
        for (unsigned i = 0; i < lean_closure_num_fixed(o); i++) dump_obj(lean_closure_get(o, i));
    } else if (lean_is_thunk(o)) {
        lean_object *v = lean_to_thunk(o)->m_value, *c = lean_to_thunk(o)->m_closure;
        if (v) dump_obj(v);
        if (c) dump_obj(c);
    } else if (lean_is_ref(o)) {
        if (lean_to_ref(o)->m_value) dump_obj(lean_to_ref(o)->m_value);
    } else if (lean_is_task(o)) {
        if (lean_to_task(o)->m_value) dump_obj(lean_to_task(o)->m_value);
    }
}

/* The code of the spawned task fixture. */
static lean_object *spawned(lean_object *unit) { (void)unit; return lean_mk_string("sp"); }

static void fixture(const char *name, lean_object *root) {
    seen_n = 0;
    printf("fixture %s %zx\n", name, (size_t)root);
    dump_obj(root);
}

/* The scalar ABI fixtures (Values.lean). For each builtin scalar type t,
   ABI_T_t is the C type Lean's compiler gave it in Values.c
   (abi_types.h, which scripts/fixtures.sh writes after checking that
   every function of t agrees on it). A value crossing the boundary
   unboxed is recorded as
     abi DIR T INDEX KIND BITS
   where DIR is `ret` (lean_fx_ret_t's result), `ext` (the argument
   Lean's code passed to the @[extern] function lom_fx_ext_t) or `in` (a
   float this program passed by its bits, below), KIND the
   AbiVal constructor of the C type (ABI_KIND) and BITS its bits, in hex. */
#include "abi_types.h"
#define ABI_KIND(x) _Generic((x), uint8_t: "u8", uint16_t: "u16", uint32_t: "u32", \
    uint64_t: "u64", float: "f32", double: "f64", lean_object *: "obj")
static unsigned long long abi_ubits(uint64_t x) { return x; }
static unsigned long long abi_f32bits(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static unsigned long long abi_f64bits(double x) { uint64_t b; memcpy(&b, &x, 8); return b; }
static unsigned long long abi_objbits(lean_object *x) { return (size_t)x; }
#define ABI_BITS(x) _Generic((x), float: abi_f32bits, double: abi_f64bits, \
    lean_object *: abi_objbits, default: abi_ubits)(x)
#define ABI_MAX 64
/* Per type: the prototypes, the results lean_fx_ret_t gave, and the
   @[extern] function, which records its argument as entry abi_i_t and
   returns entry abi_i_t + 1 (cyclically) of lean_fx_ret_t's results. */
#define ABI_DECL(t) \
    ABI_T_##t lean_fx_ret_##t(lean_object *); \
    lean_object *lean_fx_arg_##t(ABI_T_##t); \
    lean_object *lean_fx_via_##t(lean_object *); \
    lean_object *lean_fx_len_##t(lean_object *); \
    ABI_T_##t lom_fx_ext_##t(ABI_T_##t); \
    static ABI_T_##t abi_res_##t[ABI_MAX]; \
    static size_t abi_n_##t, abi_i_##t; \
    ABI_T_##t lom_fx_ext_##t(ABI_T_##t x) { \
        printf("abi ext %s %zx %s %llx\n", #t, abi_i_##t, ABI_KIND(x), ABI_BITS(x)); \
        return abi_res_##t[(abi_i_##t + 1) % abi_n_##t]; \
    }
ABI_TYPES(ABI_DECL)
/* A boxed Float32's scalar area is 4 bytes, under m_cs_sz's 8: assumed,
   not observed, as lean_box_float32 asks for sizeof(float) (lean.h:3471)
   and Lean's code for a Float32 box the same. */
static void note_box(lean_object *opt, const char *kind) {
    if (strcmp(kind, "f32") == 0) note_scalars(lean_ctor_get(opt, 0), sizeof(float));
}
static void abi_fixture(const char *dir, const char *t, const char *x, lean_object *o, const char *kind) {
    char name[128];
    snprintf(name, sizeof name, "abi_%s_%s_%s", dir, t, x);
    note_box(o, kind);
    fixture(name, o);
}
/* Each entry returned unboxed (recorded), passed back unboxed to
   lean_fx_arg_t, and passed by Lean's code to lom_fx_ext_t, whose
   result Lean boxes. */
#define ABI_RUN(t) { \
    lean_object *n = lean_fx_len_##t(lean_box(0)); \
    if (!lean_is_scalar(n) || lean_unbox(n) == 0 || lean_unbox(n) > ABI_MAX) { \
        fprintf(stderr, "dump: bad table size for %s\n", #t); return 1; } \
    abi_n_##t = lean_unbox(n); \
    for (size_t i = 0; i < abi_n_##t; i++) { \
        abi_res_##t[i] = lean_fx_ret_##t(lean_box(i)); \
        printf("abi ret %s %zx %s %llx\n", #t, i, ABI_KIND(abi_res_##t[i]), ABI_BITS(abi_res_##t[i])); \
    } \
    for (size_t i = 0; i < abi_n_##t; i++) { \
        char x[32]; snprintf(x, sizeof x, "%zx", i); \
        abi_fixture("arg", #t, x, lean_fx_arg_##t(abi_res_##t[i]), ABI_KIND(abi_res_##t[i])); \
        abi_i_##t = i; \
        abi_fixture("via", #t, x, lean_fx_via_##t(lean_box(i)), ABI_KIND(abi_res_##t[i])); \
    } }
/* Floats C passes by their bits: NaNs with payloads (signalling,
   negative, all ones), which Lean's compiled code does not produce (its
   `Float.ofBits` gives the canonical NaN), and -0.0. Each is recorded,
   as `abi in T INDEX KIND BITS`, from the bits of the argument itself. */
static const uint64_t abi_f64_in[] = {0x7ff4000000000001ULL, 0xfff8000000000001ULL,
                                      0x7fffffffffffffffULL, 0xffffffffffffffffULL, 0x8000000000000000ULL};
static const uint32_t abi_f32_in[] = {0x7fa00001U, 0xffc00001U, 0x7fffffffU, 0xffffffffU, 0x80000000U};

static lean_object *bytes(const unsigned char *b, size_t n, size_t cap) {
    lean_object *o = lean_alloc_sarray(1, n, cap);
    memcpy(lean_sarray_cptr(o), b, n);
    return o;
}
static lean_object *floats(const uint64_t *bits, size_t n) {
    lean_object *o = lean_alloc_sarray(sizeof(double), n, n);
    memcpy(lean_sarray_cptr(o), bits, n * 8);
    return o;
}
static lean_object *some(lean_object *x) {
    lean_object *o = ctor(1, 1, 0);
    lean_ctor_set(o, 0, x);
    return o;
}
static lean_object *pair(unsigned tag, lean_object *a, lean_object *b) {
    lean_object *o = ctor(tag, 2, 0);
    lean_ctor_set(o, 0, a);
    lean_ctor_set(o, 1, b);
    return o;
}
static lean_object *one(unsigned tag, lean_object *a) {
    lean_object *o = ctor(tag, 1, 0);
    lean_ctor_set(o, 0, a);
    return o;
}
/* The boxes of lean.h's lean_box_uint64 and friends, built through ctor()
   so their scalar sizes are recorded; each is checked against lean.h's own
   box below. */
static lean_object *box_u64(uint64_t v) {
    lean_object *r = ctor(0, 0, sizeof(uint64_t)); lean_ctor_set_uint64(r, 0, v); return r;
}
static lean_object *box_f64(double v) {
    lean_object *r = ctor(0, 0, sizeof(double)); lean_ctor_set_float(r, 0, v); return r;
}
static lean_object *box_f32(float v) {
    lean_object *r = ctor(0, 0, sizeof(float)); lean_ctor_set_float32(r, 0, v); return r;
}
static lean_object *box_usize(size_t v) {
    lean_object *r = ctor(0, 0, sizeof(size_t)); lean_ctor_set_usize(r, 0, v); return r;
}
static int same_bytes(lean_object *a, lean_object *b) {
    size_t n = lean_object_byte_size(a);
    if (n != lean_object_byte_size(b)) return 0;
    /* skip m_rc; compare the rest of the header and the body */
    return memcmp((char *)a + 4, (char *)b + 4, n - 4) == 0;
}

static int ok(lean_object *r) {
    if (lean_io_result_is_ok(r)) return 1;
    lean_io_result_show_error(r);
    return 0;
}

/* `x` written to a compacted region and read back. */
static lean_object *compacted(const char *dir, const char *name, lean_object *x) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s.region", dir, name);
    lean_object *fname = lean_mk_string(path);
    lean_object *key = l_Lean_Name_mkStr1(lean_mk_string(name));
    lean_object *deps = lean_alloc_array(0, 0);
    if (!ok(lean_compacted_region_save(fname, key, x, deps, lean_box(0), 0))) return NULL;
    lean_object *r = lean_compacted_region_read(fname, deps);
    if (!ok(r)) return NULL;
    return lean_ctor_get(lean_io_result_get_value(r), 0);
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: dump SCRATCHDIR\n"); return 2; }
    lean_initialize();
    if (!ok(initialize_Values(1))) return 1;
    lean_io_mark_end_initialization();
    int bad = 0;
    if (!same_bytes(box_u64(0xdeadbeefcafebabeULL), lean_box_uint64(0xdeadbeefcafebabeULL))) bad = 1;
    if (!same_bytes(box_f64(-0.0), lean_box_float(-0.0))) bad = 1;
    if (!same_bytes(box_f32(1.25f), lean_box_float32(1.25f))) bad = 1;
    if (!same_bytes(box_usize(77), lean_box_usize(77))) bad = 1;
    if (bad) { fprintf(stderr, "dump: a box differs from lean.h's\n"); return 1; }

    static const unsigned char b4[] = {0, 1, 255, 128};
    fixture("ba_empty", bytes(b4, 0, 0));
    fixture("ba_bytes", bytes(b4, 4, 7));
    static const uint64_t fl[] = {0x3ff8000000000000ULL, 0x8000000000000000ULL,
                                  0x7ff8000000000001ULL, 0xfff0000000000000ULL};
    fixture("fa", floats(fl, 4));
    fixture("str_empty", lean_mk_string(""));
    fixture("str_ascii", lean_mk_string("hello"));
    fixture("str_utf8", lean_mk_string("h\xc3\xa9llo \xe2\x82\xac\xf0\x9d\x84\x9e"));

    lean_object *a = lean_alloc_array(0, 4);
    a = lean_array_push(a, lean_box(1)); a = lean_array_push(a, lean_box(2));
    a = lean_array_push(a, lean_box(255));
    fixture("arr_u8", a);
    a = lean_alloc_array(0, 2);
    a = lean_array_push(a, box_u64(0)); a = lean_array_push(a, box_u64(UINT64_MAX));
    fixture("arr_u64", a);
    a = lean_alloc_array(0, 1); a = lean_array_push(a, box_f64(2.5));
    fixture("arr_float", a);
    a = lean_alloc_array(0, 2);
    a = lean_array_push(a, lean_mk_string("a")); a = lean_array_push(a, lean_mk_string("bc"));
    fixture("arr_str", a);
    lean_object *s = lean_mk_string("shared");
    a = lean_alloc_array(0, 2); lean_inc(s);
    a = lean_array_push(a, s); a = lean_array_push(a, s);
    fixture("arr_shared", a);
    fixture("arr_empty", lean_alloc_array(0, 0));

    fixture("nat_42", lean_usize_to_nat(42));
    fixture("nat_max_small", lean_usize_to_nat(LEAN_MAX_SMALL_NAT));
    fixture("int_neg5", lean_int64_to_int(-5));
    fixture("int_min", lean_int64_to_int(INT32_MIN));
    fixture("int_max", lean_int64_to_int(INT32_MAX));

    fixture("opt_none", lean_box(0));
    fixture("opt_some_nat", some(lean_box(7)));
    fixture("opt_some_str", some(lean_mk_string("x")));
    fixture("opt_some_u64", some(box_u64(0xdeadbeefcafebabeULL)));
    fixture("opt_some_negzero", some(box_f64(-0.0)));
    fixture("opt_some_f32", some(box_f32(1.25f)));
    fixture("opt_some_usize", some(box_usize(77)));
    fixture("opt_some_bool", some(lean_box(1)));
    fixture("opt_some_char", some(lean_box(0xe9)));
    fixture("opt_some_unit", some(lean_box(0)));
    fixture("opt_some_i8", some(lean_box((uint8_t)(int8_t)-3)));

    fixture("prod", pair(0, lean_box(3), lean_mk_string("x")));
    fixture("sum_inl", one(0, lean_box(1)));
    fixture("sum_inr", one(1, lean_mk_string("r")));
    fixture("except_error", one(0, lean_mk_string("e")));
    fixture("except_ok", one(1, lean_box(9)));
    fixture("list_nil", lean_box(0));
    fixture("list_123", pair(1, lean_box(1), pair(1, lean_box(2), pair(1, lean_box(3), lean_box(0)))));

    lean_object *mt = some(lean_mk_string("mt"));
    lean_mark_mt(mt);
    fixture("mt_opt_str", mt);
    lean_object *pe = lean_alloc_array(0, 1); pe = lean_array_push(pe, lean_mk_string("p"));
    lean_mark_persistent(pe);
    fixture("persistent_arr", pe);

    /* Closures and thunks, from this program and from Lean. */
    printf("fn lean_fx_list %zx\n", (size_t)(void *)lean_fx_list);
    lean_object *cl = lean_alloc_closure((void *)lean_fx_list, 3, 2);
    lean_closure_set(cl, 0, lean_box(4)); lean_closure_set(cl, 1, lean_mk_string("cap"));
    fixture("closure_c", cl);
    fixture("closure_lean", lean_fx_closure(lean_box(5)));
    fixture("thunk_lean", lean_fx_thunk(lean_box(6)));
    lean_object *th = lean_fx_thunk(lean_box(7)); lean_thunk_get(th);
    fixture("thunk_forced", th);

    /* Completed tasks: `m_imp` is null (`alloc_task`). */
    fixture("task_pure", lean_task_pure(lean_mk_string("t")));
    fixture("lean_task", lean_fx_task(lean_box(5)));
    /* A task run by a worker of the task manager (one worker, whatever
       LEAN_NUM_THREADS says): `m_cs_sz` 0 (`lean_set_task_header`). After
       it completes, the task manager is finalized, which joins the
       worker, so its writes (`m_value`, and `resolve_core`'s clearing of
       `m_imp`) happen before the dump reads the bytes. */
    lean_init_task_manager_using(1);
    lean_object *sp = lean_task_spawn_core(lean_alloc_closure((void *)spawned, 1, 0), 0, false);
    lean_task_get(sp);
    lean_finalize_task_manager();
    if (sp->m_cs_sz != 0) { fprintf(stderr, "dump: the spawned task did not run on a worker\n"); return 1; }
    fixture("task_spawned", sp);

    /* Big numbers (`ByteArray`s holding their `BigNat`), built by the
       runtime's primitives. */
    fixture("nat_big_u64", lean_uint64_to_nat(UINT64_MAX));
    fixture("nat_big_usize", lean_usize_to_nat((size_t)1 << 63));
    fixture("nat_big_cstr", lean_cstr_to_nat("1267650600228229401496703205376"));
    fixture("nat_big_add", lean_nat_add(lean_uint64_to_nat(UINT64_MAX), lean_box(1)));
    fixture("nat_big_mul", lean_nat_mul(lean_uint64_to_nat(UINT64_MAX), lean_uint64_to_nat(UINT64_MAX)));
    fixture("int_big_neg", lean_int64_to_int(INT64_MIN));
    fixture("int_big_pos", lean_int64_to_int(INT64_MAX));
    /* 2^31: a small `Nat` but a big `Int`, so an object. */
    fixture("int_big_2p31", lean_int64_to_int((int64_t)1 << 31));
    fixture("int_big_mul", lean_int_mul(lean_int64_to_int(INT64_MIN), lean_int64_to_int(INT64_MAX)));
    fixture("opt_some_bignat", some(lean_uint64_to_nat(UINT64_MAX)));
    lean_object *bn = lean_cstr_to_nat("340282366920938463463374607431768211457");
    a = lean_alloc_array(0, 3); lean_inc(bn);
    a = lean_array_push(a, bn); a = lean_array_push(a, lean_box(3)); a = lean_array_push(a, bn);
    fixture("arr_bignat", a);
    lean_object *mtn = some(lean_uint64_to_nat(UINT64_MAX));
    lean_mark_mt(mtn);
    fixture("mt_bignat", mtn);
    /* And by Lean's compiled code. */
    fixture("lean_bignat", lean_fx_bignat(lean_box(5)));
    fixture("lean_bigint", lean_fx_bigint(lean_box(5)));
    fixture("lean_bignat_list", lean_fx_bignat_list(lean_box(5)));

    /* The initialized runtime's word size (the target-platform row). */
    fixture("num_bits", lean_fx_num_bits(lean_box(0)));

    /* Lean's closed terms, emitted as static objects. */
    fixture("lean_opt_str", lean_fx_opt_str(lean_box(0)));
    fixture("lean_list_lit", lean_fx_list_lit(lean_box(0)));
    fixture("lean_prod_lit", lean_fx_prod_lit(lean_box(0)));
    fixture("lean_sum_lit", lean_fx_sum_lit(lean_box(0)));
    fixture("lean_except_lit", lean_fx_except_lit(lean_box(0)));
    fixture("lean_arr_lit", lean_fx_arr_lit(lean_box(0)));
    fixture("lean_u64_lit", lean_fx_u64_lit(lean_box(0)));
    /* Values Lean's compiled code builds at run time. */
    fixture("lean_list", lean_fx_list(lean_box(4)));
    fixture("lean_opt", lean_fx_opt(lean_box(12)));
    fixture("lean_u64", lean_fx_u64(lean_box(5)));
    fixture("lean_float", lean_fx_float(lean_box(3)));
    fixture("lean_bytes", lean_fx_bytes(lean_box(5)));
    fixture("lean_str", lean_fx_str(lean_box(3)));
    fixture("lean_arr", lean_fx_arr(lean_box(3)));
    /* Every scalar type, boxed by Lean's code inside an `Option`. */
    fixture("lean_u16", lean_fx_u16(lean_box(5)));
    fixture("lean_u32", lean_fx_u32(lean_box(5)));
    fixture("lean_i8", lean_fx_i8(lean_box(5)));
    fixture("lean_i16", lean_fx_i16(lean_box(5)));
    fixture("lean_i32", lean_fx_i32(lean_box(5)));
    fixture("lean_i64", lean_fx_i64(lean_box(5)));
    fixture("lean_isize", lean_fx_isize(lean_box(5)));
    fixture("lean_usize", lean_fx_usize(lean_box(5)));
    lean_object *f32 = lean_fx_f32(lean_box(5));
    note_scalars(lean_ctor_get(f32, 0), sizeof(float));
    fixture("lean_f32", f32);
    fixture("lean_char", lean_fx_char(lean_box(5)));
    fixture("lean_bool", lean_fx_bool(lean_box(5)));

    /* Object fields and scalar bytes together: a UInt64 then a UInt32
       after two object fields. */
    lean_object *mixed = ctor(0, 2, 12);
    lean_ctor_set(mixed, 0, lean_box(1)); lean_ctor_set(mixed, 1, lean_mk_string("m"));
    lean_ctor_set_uint64(mixed, 2 * sizeof(void *), 0x0102030405060708ULL);
    lean_ctor_set_uint32(mixed, 2 * sizeof(void *) + 8, 0x0a0b0c0dU);
    fixture("ctor_mixed", mixed);
    /* Linearly marked arrays: the mark is m_other's top bit. */
    fixture("ba_linear", lean_sarray_mark_linear(bytes(b4, 4, 4)));
    a = lean_alloc_array(0, 1); a = lean_array_push(a, lean_box(3));
    fixture("arr_linear", lean_array_mark_linear(a));
    fixture("str_linear", lean_string_mark_linear(lean_mk_string("lin")));
    /* ST refs, holding a value and taken. */
    /* (`BaseIO` functions return their value, not an IO result.) */
    fixture("ref_full", lean_st_mk_ref(lean_box(3)));
    lean_object *ref = lean_st_mk_ref(lean_mk_string("t"));
    lean_dec(lean_st_ref_take(ref));
    fixture("ref_taken", ref);

    /* A constructor above MI_SMALL_SIZE_MAX (1024 bytes), which
       lean_alloc_small_object allocates with mi_malloc. */
    lean_object *big = ctor(0, 0, LEAN_MAX_CTOR_SCALARS_SIZE);
    for (unsigned i = 0; i < LEAN_MAX_CTOR_SCALARS_SIZE; i++) lean_ctor_set_uint8(big, i, (uint8_t)(i % 251));
    fixture("ctor_large", big);

    /* Compacted regions. */
    const char *dir = argv[1];
    lean_object *c;
#define COMPACTED(name, x) \
    if (!(c = compacted(dir, name, x))) return 1; \
    fixture(name, c);
    COMPACTED("cmp_opt", lean_fx_opt(lean_box(12)));
    COMPACTED("cmp_list", lean_fx_list(lean_box(3)));
    COMPACTED("cmp_arr", lean_fx_arr(lean_box(3)));
    COMPACTED("cmp_bytes", lean_fx_bytes(lean_box(5)));
    COMPACTED("cmp_str", lean_fx_str(lean_box(3)));
    COMPACTED("cmp_u64", lean_fx_u64(lean_box(5)));
    COMPACTED("cmp_float", lean_fx_float(lean_box(3)));
    COMPACTED("cmp_lit", lean_fx_sum_lit(lean_box(0)));
    /* Compacted big numbers are compacted scalar arrays. */
    COMPACTED("cmp_bignat", lean_fx_bignat(lean_box(5)));
    COMPACTED("cmp_bigint", lean_fx_bigint(lean_box(5)));
    COMPACTED("cmp_bignat_list", lean_fx_bignat_list(lean_box(5)));
    /* Derived representations: user inductives built by Lean's code. */
    lean_object *d = lean_fx_rec(lean_box(5));
    note_scalars(d, SSZ_REC);
    fixture("derived_rec", d);
    d = lean_fx_shapes(lean_box(5)); note_shapes(d);
    fixture("derived_shapes", d);
    d = lean_fx_shape_lit(lean_box(0)); note_shapes(d);
    fixture("derived_shape_lit", d);
    fixture("derived_colors", lean_fx_colors(lean_box(5)));
    fixture("derived_color", lean_box(lean_fx_color(lean_box(5))));
    fixture("derived_meters", lean_fx_meters(lean_box(5)));
    /* A single-field structure returned as a uint64_t, boxed here. */
    fixture("derived_meters_raw", box_u64(lean_fx_meters_raw(lean_box(5))));
    /* `BaseIO` results, returned as the value's own C type (the scalars
       boxed here), and `EIO`/`IO` result objects, `ok` and `error`. */
    fixture("io_base_usize", box_usize(lean_fx_base_usize(41)));
    fixture("io_base_u64", box_u64(lean_fx_base_u64(lean_box(5))));
    fixture("io_base_opt", lean_fx_base_opt(lean_box(5)));
    /* lean.h's accessors agree: `is_ok`/`is_error` and the value or error
       in field 0. */
    lean_object *io_ok[] = {lean_fx_eio(lean_box(5)), lean_fx_io_u64(lean_box(5)), lean_fx_io_noarg(),
                            lean_io_result_mk_ok(lean_box(7))};
    lean_object *io_err[] = {lean_fx_eio(lean_box(0)), lean_fx_io_u64(lean_box(0)),
                             lean_io_result_mk_error(lean_mk_string("e"))};
    for (unsigned i = 0; i < 4; i++)
        if (!lean_io_result_is_ok(io_ok[i]) || lean_io_result_is_error(io_ok[i]) ||
            lean_io_result_get_value(io_ok[i]) != lean_ctor_get(io_ok[i], 0)) {
            fprintf(stderr, "dump: ok result %u disagrees with lean.h\n", i); return 1;
        }
    for (unsigned i = 0; i < 3; i++)
        if (lean_io_result_is_ok(io_err[i]) || !lean_io_result_is_error(io_err[i]) ||
            lean_io_result_get_error(io_err[i]) != lean_ctor_get(io_err[i], 0)) {
            fprintf(stderr, "dump: error result %u disagrees with lean.h\n", i); return 1;
        }
    fixture("io_eio_ok", io_ok[0]);
    fixture("io_ok", io_ok[1]);
    fixture("io_noarg", io_ok[2]);
    fixture("io_mk_ok", io_ok[3]);
    /* The `IO` error of Lean's `throw (.userError "zero")`, an `IO.Error`. */
    note_ioerr(lean_io_result_get_error(io_err[1]));
    fixture("io_eio_error", io_err[0]);
    fixture("io_error", io_err[1]);
    fixture("io_mk_error", io_err[2]);
    /* `IO.Error` values from the runtime's own constructors: the
       `lean_mk_io_*` functions `Init` exports for the runtime's C, one
       fixture each, every constructor covered (codes 0x1a2b3c40 + i, four
       distinct nonzero bytes, filename "f", details "d"). */
    {
        typedef lean_object *(*mk_file)(lean_object *, uint32_t, lean_object *);
        typedef lean_object *(*mk_code)(uint32_t, lean_object *);
        static const struct { const char *name; mk_file f; } files[] = {
            {"already_exists_file", lean_mk_io_error_already_exists_file},
            {"inappropriate_type_file", lean_mk_io_error_inappropriate_type_file},
            {"interrupted", lean_mk_io_error_interrupted},
            {"invalid_argument_file", lean_mk_io_error_invalid_argument_file},
            {"no_file_or_directory", lean_mk_io_error_no_file_or_directory},
            {"no_such_thing_file", lean_mk_io_error_no_such_thing_file},
            {"permission_denied_file", lean_mk_io_error_permission_denied_file},
            {"resource_exhausted_file", lean_mk_io_error_resource_exhausted_file}};
        static const struct { const char *name; mk_code f; } codes[] = {
            {"already_exists", lean_mk_io_error_already_exists},
            {"hardware_fault", lean_mk_io_error_hardware_fault},
            {"illegal_operation", lean_mk_io_error_illegal_operation},
            {"inappropriate_type", lean_mk_io_error_inappropriate_type},
            {"invalid_argument", lean_mk_io_error_invalid_argument},
            {"no_such_thing", lean_mk_io_error_no_such_thing},
            {"other_error", lean_mk_io_error_other_error},
            {"permission_denied", lean_mk_io_error_permission_denied},
            {"protocol_error", lean_mk_io_error_protocol_error},
            {"resource_busy", lean_mk_io_error_resource_busy},
            {"resource_exhausted", lean_mk_io_error_resource_exhausted},
            {"resource_vanished", lean_mk_io_error_resource_vanished},
            {"time_expired", lean_mk_io_error_time_expired},
            {"unsatisfied_constraints", lean_mk_io_error_unsatisfied_constraints},
            {"unsupported_operation", lean_mk_io_error_unsupported_operation}};
        char name[64];
        for (unsigned i = 0; i < sizeof files / sizeof files[0]; i++) {
            lean_object *e = files[i].f(lean_mk_string("f"), 0x1a2b3c40 + i, lean_mk_string("d"));
            note_ioerr(e); snprintf(name, sizeof name, "ioerr_%s", files[i].name); fixture(name, e);
        }
        for (unsigned i = 0; i < sizeof codes / sizeof codes[0]; i++) {
            lean_object *e = codes[i].f(0x1a2b3c40 + i, lean_mk_string("d"));
            note_ioerr(e); snprintf(name, sizeof name, "ioerr_%s", codes[i].name); fixture(name, e);
        }
        lean_object *e = lean_mk_io_user_error(lean_mk_string("boom"));
        note_ioerr(e); fixture("ioerr_user", e);
        fixture("ioerr_eof", lean_mk_io_error_eof(lean_box(0)));
        /* lean_decode_io_error (src/runtime/io.cpp), the runtime's errno
           decoder, with and without a filename; details are libuv's
           uv_strerror text. An unknown errno is an `otherError`. */
        static const struct { const char *name; int err; int file; } decs[] = {
            {"dec_enoent", ENOENT, 1}, {"dec_eacces", EACCES, 0}, {"dec_eexist", EEXIST, 1},
            {"dec_eintr", EINTR, 0}, {"dec_eio", EIO, 0}, {"dec_ebusy", EBUSY, 0},
            {"dec_unknown", 4000, 0}};
        lean_object *fn = lean_mk_string("f");
        for (unsigned i = 0; i < sizeof decs / sizeof decs[0]; i++) {
            e = lean_decode_io_error(decs[i].err, decs[i].file ? fn : NULL);
            note_ioerr(e); snprintf(name, sizeof name, "ioerr_%s", decs[i].name); fixture(name, e);
        }
        /* Built by Lean's code. */
        lean_object *l = lean_fx_io_errs(lean_box(5));
        for (lean_object *c = l; !lean_is_scalar(c); c = lean_ctor_get(c, 1)) note_ioerr(lean_ctor_get(c, 0));
        fixture("ioerr_lean", l);
        /* An `IO` action that failed in the runtime: an error result whose
           field is the decoded `IO.Error`. */
        /* scripts/fixtures.sh runs this program in its fresh scratch
           directory (from mktemp), so the relative path `lom-missing/x`
           fails with ENOENT whatever the host's filesystem holds. */
        lean_object *r = lean_fx_io_missing(lean_box(0));
        if (!lean_io_result_is_error(r)) { fprintf(stderr, "dump: lean_fx_io_missing did not fail\n"); return 1; }
        note_ioerr(lean_io_result_get_error(r));
        fixture("ioerr_missing", r);
    }
    d = lean_fx_tree(lean_box(5)); note_tree(d);
    fixture("derived_tree", d);
    if (!(c = compacted(dir, "cmp_tree", lean_fx_tree(lean_box(5))))) return 1;
    note_tree(c); fixture("cmp_tree", c);
    if (!(c = compacted(dir, "cmp_shapes", lean_fx_shapes(lean_box(5))))) return 1;
    note_shapes(c); fixture("cmp_shapes", c);

    /* The scalar ABI: every builtin scalar type, unboxed across an
       @[export] and an @[extern] boundary in both directions. */
    ABI_TYPES(ABI_RUN)
    for (size_t i = 0; i < sizeof abi_f64_in / sizeof abi_f64_in[0]; i++) {
        char x[32]; double v; snprintf(x, sizeof x, "%llx", (unsigned long long)abi_f64_in[i]);
        memcpy(&v, &abi_f64_in[i], 8);
        printf("abi in float %zx %s %llx\n", i, ABI_KIND(v), ABI_BITS(v));
        abi_fixture("bits", "float", x, lean_fx_arg_float(v), "f64");
    }
    for (size_t i = 0; i < sizeof abi_f32_in / sizeof abi_f32_in[0]; i++) {
        char x[32]; float v; snprintf(x, sizeof x, "%x", abi_f32_in[i]);
        memcpy(&v, &abi_f32_in[i], 4);
        printf("abi in float32 %zx %s %llx\n", i, ABI_KIND(v), ABI_BITS(v));
        abi_fixture("bits", "float32", x, lean_fx_arg_float32(v), "f32");
    }
    /* Every scalar type in one constructor, at the scalar offsets the
       compiler's layout gives (SSZ_ALLSCALARS, scripts/fixtures.sh). */
    for (unsigned i = 0; i < 12; i++) {
        char name[32]; snprintf(name, sizeof name, "abi_scalars_%x", i);
        d = lean_fx_scalars(lean_box(i)); note_scalars(d, SSZ_ALLSCALARS);
        fixture(name, d);
    }
    return 0;
}
