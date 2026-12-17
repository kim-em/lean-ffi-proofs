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
*/
#include <lean/lean.h>
#include <stdio.h>
#include <limits.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>

void lean_initialize_runtime_module(void);

static void hex(const void *p, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", ((const unsigned char *)p)[i]);
}

int main(void) {
    lean_initialize_runtime_module();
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
    return 0;
}
