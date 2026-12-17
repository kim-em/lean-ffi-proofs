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
where SIZE is `lean_object_byte_size`, SCALARS the scalar-area size of a
constructor as this program built it (0 otherwise), and BYTES the SIZE
bytes from ADDR.
*/
#include <lean/lean.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

void lean_initialize_runtime_module(void);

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
static unsigned scalar_size(lean_object *o) {
    for (int i = 0; i < ss_n; i++) if (ss_obj[i] == o) return ss_size[i];
    return 0;
}

static lean_object *seen[MAXOBJS];
static int seen_n;

static void dump_obj(lean_object *o) {
    if (lean_is_scalar(o)) return;
    for (int i = 0; i < seen_n; i++) if (seen[i] == o) return;
    seen[seen_n++] = o;
    size_t sz = lean_object_byte_size(o);
    unsigned char *p = (unsigned char *)o;
    printf("obj %zx %zx %x ", (size_t)o, sz, lean_is_ctor(o) ? scalar_size(o) : 0);
    for (size_t i = 0; i < sz; i++) printf("%02x", p[i]);
    printf("\n");
    if (lean_is_ctor(o)) {
        for (unsigned i = 0; i < lean_ctor_num_objs(o); i++) dump_obj(lean_ctor_get(o, i));
    } else if (lean_is_array(o)) {
        for (size_t i = 0; i < lean_array_size(o); i++) dump_obj(lean_array_get_core(o, i));
    }
}

static void fixture(const char *name, lean_object *root) {
    seen_n = 0;
    printf("fixture %s %zx\n", name, (size_t)root);
    dump_obj(root);
}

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

int main(void) {
    lean_initialize_runtime_module();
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
    return 0;
}
