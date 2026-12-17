/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The contract fixtures (PLAN.md, *Testing*): calls runtime functions and
prints what they did, for `contractcheck` to compare with the contracts
in `LeanFFICore.Runtime` and the count primitives in `LeanFFICore.RC`.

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
  fobj K N SZ           lean_free_object of a kind K (as for del) of N
        fields or capacity N: SZ as in FREES
  num T OP A B RES      a big-number call (milestone 5) on the `Nat`s
        (T n) or `Int`s (T i) A and B, in decimal (B - for a unary call),
        built by lean_cstr_to_nat / lean_cstr_to_int (or lean_box): OP add,
        sub, mul (lean_nat_add ..., or the big function itself, badd, bsub,
        bmul), eq, lt, le (lean_nat_dec_eq ..., beq, blt, ble for the big
        ones), u64 (lean_uint64_to_nat(A)), usize (lean_usize_to_nat(A)),
        i64 (lean_int64_to_int(A)). RES: bB for a returned bool; sW for a
        returned tagged scalar W; mADDR:BYTES:LIMBS:OPS for a big number, its
        24 struct bytes, the limbs at its `_mp_d`, and the big operands'
        limb blocks D.ALLOC (or -).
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
*/
#include <lean/lean.h>
#include <stdio.h>
#include <limits.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <gmp.h>

void lean_initialize_runtime_module(void);

static void hex(const void *p, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", ((const unsigned char *)p)[i]);
}

/* The frees the runtime makes, through the linker's --wrap: each call to
   mi_free or mi_free_size from the runtime library is logged while
   `logging` is set. Addresses are kept as integers, saved before the
   free ends the block's lifetime, and compared only as integers. */
void __real_mi_free(void *p);
void __real_mi_free_size(void *p, size_t n);
enum { MAXLOG = 64 };
static int logging, nlog;
static uintptr_t logp[MAXLOG];
static long long logsz[MAXLOG];
static void note(void *p, long long n) {
    if (logging && nlog < MAXLOG) { logp[nlog] = (uintptr_t)p; logsz[nlog] = n; nlog++; }
}
/* mimalloc's mi_free_size calls mi_free, through the wrapper too: that
   inner call is the same free, and is not logged again. */
static int inner;
void __wrap_mi_free(void *p) { if (!inner) note(p, -1); __real_mi_free(p); }
void __wrap_mi_free_size(void *p, size_t n) {
    note(p, (long long)n);
    inner = 1; __real_mi_free_size(p, n); inner = 0;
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

/* A graph node: kind, count, capacity and fields (>= 0 a node, < 0 the
   tagged scalar -f). */
typedef struct { char kind; int rc; unsigned cap; int nf; long long f[4]; } node;

static lean_object *mk(char kind, unsigned nf, unsigned cap) {
    switch (kind) {
    case 'c': return lean_alloc_ctor(0, nf, 0);
    case 'a': return lean_alloc_array(nf, cap);
    case 's': {
        size_t sz = cap < 3 ? cap : 3;
        lean_object *o = lean_alloc_sarray(1, sz, cap);
        memcpy(lean_sarray_cptr(o), "abc", sz);
        return o;
    }
    default: {
        lean_object *o = lean_alloc_string(3, cap, 2);
        memcpy((char *)lean_string_cstr(o), "hi", 3);
        return o;
    }
    }
}

static void graph(const char *call, const node *g, int n) {
    lean_object *objs[8];
    uintptr_t addrs[8];
    for (int i = 0; i < n; i++) { objs[i] = mk(g[i].kind, g[i].nf, g[i].cap); addrs[i] = (uintptr_t)objs[i]; }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < g[i].nf; j++) {
            lean_object *w = g[i].f[j] >= 0 ? objs[g[i].f[j]] : (lean_object *)(size_t)(-g[i].f[j]);
            if (g[i].kind == 'c') lean_ctor_set(objs[i], j, w);
            else lean_array_set_core(objs[i], j, w);
        }
        objs[i]->m_rc = g[i].rc;
    }
    printf("del %s ", call);
    for (int i = 0; i < n; i++) {
        printf("%s%c.%d.%x", i ? "," : "", g[i].kind, g[i].rc, g[i].cap);
        for (int j = 0; j < g[i].nf; j++) {
            if (g[i].f[j] >= 0) printf(".n%lld", g[i].f[j]); else printf(".s%llx", -g[i].f[j]);
        }
    }
    nlog = 0; logging = 1;
    if (call[0] == 'd') lean_dec_ref(objs[0]); else lean_dec_ref_cold(objs[0]);
    logging = 0;
    frees(addrs, n);
    int any = 0;
    for (int i = 0; i < n; i++) {
        if (was_freed(addrs[i])) continue;
        /* not freed: the object is still live, so its pointer is valid */
        printf("%s%d.%d", any ? "," : " ", i, objs[i]->m_rc);
        any = 1;
    }
    if (!any) printf(" -");
    printf("\n");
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


/* A number result: sW, or mADDR:STRUCT:LIMBS:OPS for a big number, OPS
   the limb blocks D.ALLOC of the big operands (or -) as they were before
   the call (`snap`), which the result's limbs must be apart from. */
static char opsbuf[128];
static void snap(lean_object *a, lean_object *b) {
    size_t l = 0;
    opsbuf[0] = 0;
    lean_object *xs[2] = {a, b};
    for (int i = 0; i < 2; i++) {
        lean_object *x = xs[i];
        if (!x || lean_is_scalar(x) || !lean_is_mpz(x)) continue;
        __mpz_struct *m = (__mpz_struct *)((char *)x + sizeof(lean_object));
        l += (size_t)snprintf(opsbuf + l, sizeof opsbuf - l, "%s%zx.%x", l ? "," : "",
            (size_t)m->_mp_d, (unsigned)m->_mp_alloc);
    }
    if (l == 0) snprintf(opsbuf, sizeof opsbuf, "-");
}
static void num_res(lean_object *r) {
    if (lean_is_scalar(r)) { printf(" s%zx\n", (size_t)r); return; }
    __mpz_struct *m = (__mpz_struct *)((char *)r + sizeof(lean_object));
    size_t n = (size_t)(m->_mp_size < 0 ? -m->_mp_size : m->_mp_size);
    printf(" m%zx:", (size_t)r); hex(r, 24); printf(":");
    if (n) hex(m->_mp_d, 8 * n); else printf("-");
    printf(":%s\n", opsbuf);
}
/* The self-test's mutation: the result of 1 * 2^64 and its big operand
   exchange GMP blocks after the call (both still hold 2^64, at disjoint
   blocks), so the result uses the operand's original block. */
static lean_object *limbswap(lean_object *r, lean_object *b, const char *x, const char *y) {
#ifdef MUTATE_LIMBSWAP
    if (!strcmp(x, "1") && !strcmp(y, "18446744073709551616") && !lean_is_scalar(r)) {
        __mpz_struct *mr = (__mpz_struct *)((char *)r + sizeof(lean_object));
        __mpz_struct *mb = (__mpz_struct *)((char *)b + sizeof(lean_object));
        __mpz_struct t = *mr; mr->_mp_d = mb->_mp_d; mr->_mp_alloc = mb->_mp_alloc;
        mb->_mp_d = t._mp_d; mb->_mp_alloc = t._mp_alloc;
    }
#else
    (void)b; (void)x; (void)y;
#endif
    return r;
}
static lean_object *mknat(const char *s) { return lean_cstr_to_nat(s); }
static lean_object *mkint(const char *s) { return lean_cstr_to_int(s); }
static int is_big(lean_object *o) { return !lean_is_scalar(o); }

static void nums(void) {
    static const char *ns[] = {"0", "1", "5", "9223372036854775806", "9223372036854775807",
        "9223372036854775808", "18446744073709551615", "18446744073709551616",
        "340282366920938463463374607431768211456", "1267650600228229401496703205381"};
    const size_t nn = sizeof ns / sizeof ns[0];
    for (size_t i = 0; i < nn; i++) for (size_t j = 0; j < nn; j++) {
        const char *x = ns[i], *y = ns[j];
        lean_object *a = mknat(x), *b = mknat(y);
        snap(a, b); printf("num n add %s %s", x, y); num_res(lean_nat_add(a, b));
        snap(a, b); printf("num n sub %s %s", x, y); num_res(lean_nat_sub(a, b));
        snap(a, b); printf("num n mul %s %s", x, y); num_res(lean_nat_mul(a, b));
        printf("num n eq %s %s b%d\n", x, y, lean_nat_dec_eq(a, b));
        printf("num n lt %s %s b%d\n", x, y, lean_nat_dec_lt(a, b));
        printf("num n le %s %s b%d\n", x, y, lean_nat_dec_le(a, b));
        if (is_big(a) || is_big(b)) {
            snap(a, b); printf("num n badd %s %s", x, y); num_res(lean_nat_big_add(a, b));
            snap(a, b); printf("num n bmul %s %s", x, y); num_res(limbswap(lean_nat_big_mul(a, b), b, x, y));
            printf("num n beq %s %s b%d\n", x, y, lean_nat_big_eq(a, b));
            printf("num n blt %s %s b%d\n", x, y, lean_nat_big_lt(a, b));
            printf("num n ble %s %s b%d\n", x, y, lean_nat_big_le(a, b));
        }
        lean_dec(a); lean_dec(b);
    }
    static const uint64_t us[] = {0, 1, 0x7ffffffffffffffeULL, 0x7fffffffffffffffULL,
        0x8000000000000000ULL, 0x8000000000000001ULL, UINT64_MAX};
    for (size_t i = 0; i < sizeof us / sizeof us[0]; i++) {
        snap(NULL, NULL); printf("num n u64 %llu -", (unsigned long long)us[i]); num_res(lean_uint64_to_nat(us[i]));
        snap(NULL, NULL); printf("num n usize %llu -", (unsigned long long)us[i]); num_res(lean_usize_to_nat((size_t)us[i]));
    }
    static const char *is[] = {"0", "-1", "2147483647", "2147483648", "-2147483648", "-2147483649",
        "9223372036854775807", "-9223372036854775808", "-1267650600228229401496703205381"};
    const size_t ni = sizeof is / sizeof is[0];
    for (size_t i = 0; i < ni; i++) for (size_t j = 0; j < ni; j++) {
        const char *x = is[i], *y = is[j];
        lean_object *a = mkint(x), *b = mkint(y);
        snap(a, b); printf("num i add %s %s", x, y); num_res(lean_int_add(a, b));
        snap(a, b); printf("num i sub %s %s", x, y); num_res(lean_int_sub(a, b));
        snap(a, b); printf("num i mul %s %s", x, y); num_res(lean_int_mul(a, b));
        if (is_big(a) || is_big(b)) {
            snap(a, b); printf("num i badd %s %s", x, y); num_res(lean_int_big_add(a, b));
            printf("num i beq %s %s b%d\n", x, y, lean_int_big_eq(a, b));
            printf("num i blt %s %s b%d\n", x, y, lean_int_big_lt(a, b));
            printf("num i ble %s %s b%d\n", x, y, lean_int_big_le(a, b));
        }
        lean_dec(a); lean_dec(b);
    }
    static const int64_t s64[] = {0, -1, INT32_MAX, (int64_t)INT32_MAX + 1, INT32_MIN,
        (int64_t)INT32_MIN - 1, INT64_MAX, INT64_MIN};
    for (size_t i = 0; i < sizeof s64 / sizeof s64[0]; i++) {
        snap(NULL, NULL); printf("num i i64 %lld -", (long long)s64[i]); num_res(lean_int64_to_int(s64[i]));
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
static lean_object *apfresh(void) {
    lean_object *c = lean_alloc_closure((void *)rec1, 1, 0);
    apnew = (uintptr_t)c; apnew_at = nlog;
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

int main(void) {
    lean_initialize_runtime_module();
    nums();
    applies();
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
        {7, 0, 1}, {0, 0, 1023}, {2, 255, 0}, {0, 255, 1023}, {5, 1, 7}};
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
    return 0;
}
