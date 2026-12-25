/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/*
The layout check (PLAN.md, *Testing*): every constant of
`LeanObjectModel.Layout`, and the opaque kinds' sizes and slots
(`OpaqueKind.fixedSize`, `OpaqueKind.slots`, `OpaqueKind.tag`), against the pinned
toolchain's lean.h as this compiler lays it out. lom_layout.h is
generated from the Lean definitions (`lake exe layoutheader`), and
scripts/layout-check.sh requires this file to check every macro in it,
in a CHECK (or a FIELD, at run time), or to list it in a NOT_LEAN_H, as
each compiler preprocesses this file.

Line numbers are those of lean.h in leanprover/lean4:v4.38.0-rc1 (SHA-256
2bb87584084a860720c0ee06976fbe1b669ab959e1c27cf8202a7f3e2f12ebd5, which
scripts/layout-check.sh checks). Offsets, sizes and macros are checked at
compile time; the header's bit-fields, which have no offsetof, at run
time.
*/
#include <lean/lean.h>
#include <limits.h>
#include <stddef.h>
#include "lom_layout.h"
/* No libc header: the toolchain's clang compiles this with only its own
   freestanding headers (include/clang), as it compiles lean.h for Lean. */
int printf(const char *, ...);

/* The target platform (docs/TRUST.md, the target-platform row): pointers are
   8 bytes. scripts/layout-check.sh's self-test requires this assertion to
   fail with 4 in place of 8. */
_Static_assert(sizeof(void*) == 8, "lean-object-model requires 8-byte pointers (the target-platform row)");

/* `a` and `b` are the same integer: equal, and of the same sign (so that a
   negative C value cannot equal a large unsigned Lean one). */
#define SAME(a, b) (((a) < 0) == ((b) < 0) && (a) == (b))
/* The message names both sides as written, between << and >>, so that
   scripts/layout-check.sh can tell, from this file as each compiler
   preprocesses it, which constants are checked. */
#define CHECK(a, b, what) _Static_assert(SAME(a, b), what "<<" #a "|" #b ">>")

/* Object tags (lean.h:127-139; 250 is unused, lean.h:134). */
CHECK(LeanMaxCtorTag, LOM_maxCtorTag, "lean.h:127 LeanMaxCtorTag");
CHECK(LeanPromise, LOM_tagPromise, "lean.h:128 LeanPromise");
CHECK(LeanClosure, LOM_tagClosure, "lean.h:129 LeanClosure");
CHECK(LeanArray, LOM_tagArray, "lean.h:130 LeanArray");
CHECK(LeanStructArray, LOM_tagStructArray, "lean.h:131 LeanStructArray");
CHECK(LeanScalarArray, LOM_tagScalarArray, "lean.h:132 LeanScalarArray");
CHECK(LeanString, LOM_tagString, "lean.h:133 LeanString");
CHECK(LeanThunk, LOM_tagThunk, "lean.h:135 LeanThunk");
CHECK(LeanTask, LOM_tagTask, "lean.h:136 LeanTask");
CHECK(LeanRef, LOM_tagRef, "lean.h:137 LeanRef");
CHECK(LeanExternal, LOM_tagExternal, "lean.h:138 LeanExternal");
CHECK(LeanReserved, LOM_tagReserved, "lean.h:139 LeanReserved");
CHECK(LEAN_MAX_CTOR_NUM_OBJS, LOM_maxCtorNumObjs, "lean.h:142 LEAN_MAX_CTOR_NUM_OBJS");
CHECK(LEAN_MAX_CTOR_SCALARS_SIZE, LOM_maxCtorScalarsSize, "lean.h:143 LEAN_MAX_CTOR_SCALARS_SIZE");

/* The header, lean_object (lean.h:188-193): its size and m_rc's offset
   here, the bit-fields' bytes in main. */
CHECK(sizeof(lean_object), LOM_hdrSize, "lean.h:188-193 sizeof(lean_object)");
CHECK(offsetof(lean_object, m_rc), LOM_offRc, "lean.h:189 m_rc");
CHECK(sizeof(((lean_object *)0)->m_rc), 4, "lean.h:189 m_rc is 4 bytes");

/* Object bodies. Every struct starts with its header (m_header). */
CHECK(offsetof(lean_ctor_object, m_header), 0, "lean.h:228 ctor m_header");
CHECK(offsetof(lean_ctor_object, m_objs), LOM_ctorObjsOff, "lean.h:229 ctor m_objs");
CHECK(sizeof(lean_ctor_object), LOM_ctorObjsOff, "lean.h:227-230 sizeof(lean_ctor_object)");
CHECK(offsetof(lean_array_object, m_size), LOM_offSize, "lean.h:235 array m_size");
CHECK(offsetof(lean_array_object, m_capacity), LOM_offCapacity, "lean.h:236 array m_capacity");
CHECK(offsetof(lean_array_object, m_data), LOM_arrayDataOff, "lean.h:237 array m_data");
CHECK(sizeof(((lean_array_object *)0)->m_data[0]), 8, "lean.h:237 an array element is a word");
CHECK(offsetof(lean_sarray_object, m_size), LOM_offSize, "lean.h:243 sarray m_size");
CHECK(offsetof(lean_sarray_object, m_capacity), LOM_offCapacity, "lean.h:244 sarray m_capacity");
CHECK(offsetof(lean_sarray_object, m_data), LOM_sarrayDataOff, "lean.h:245 sarray m_data");
CHECK(offsetof(lean_string_object, m_size), LOM_offSize, "lean.h:250 string m_size");
CHECK(offsetof(lean_string_object, m_capacity), LOM_offCapacity, "lean.h:251 string m_capacity");
CHECK(offsetof(lean_string_object, m_length), LOM_offLength, "lean.h:252 string m_length");
CHECK(offsetof(lean_string_object, m_data), LOM_stringDataOff, "lean.h:253 string m_data");
#define WIDTH(T, m) sizeof(((T *)0)->m)
CHECK(sizeof(lean_array_object), LOM_arrayDataOff, "lean.h:233-238 sizeof(lean_array_object)");
CHECK(sizeof(lean_sarray_object), LOM_sarrayDataOff, "lean.h:241-246 sizeof(lean_sarray_object)");
CHECK(sizeof(lean_string_object), LOM_stringDataOff, "lean.h:248-254 sizeof(lean_string_object)");
/* `BodyAt` (Encodes.lean) reads these as 8-byte words. */
CHECK(WIDTH(lean_array_object, m_size), 8, "lean.h:235 array m_size is a word");
CHECK(WIDTH(lean_array_object, m_capacity), 8, "lean.h:236 array m_capacity is a word");
CHECK(WIDTH(lean_sarray_object, m_size), 8, "lean.h:243 sarray m_size is a word");
CHECK(WIDTH(lean_sarray_object, m_capacity), 8, "lean.h:244 sarray m_capacity is a word");
CHECK(WIDTH(lean_string_object, m_size), 8, "lean.h:250 string m_size is a word");
CHECK(WIDTH(lean_string_object, m_capacity), 8, "lean.h:251 string m_capacity is a word");
CHECK(WIDTH(lean_string_object, m_length), 8, "lean.h:252 string m_length is a word");
CHECK(WIDTH(lean_sarray_object, m_data[0]), 1, "lean.h:245 sarray m_data is bytes");
CHECK(WIDTH(lean_string_object, m_data[0]), 1, "lean.h:253 string m_data is bytes");
CHECK(LEAN_LINEAR_MARK_MASK, LOM_linearMarkMask, "lean.h:258 LEAN_LINEAR_MARK_MASK");

/* lean_closure_object (lean.h:260-266). */
CHECK(offsetof(lean_closure_object, m_fun), LOM_offFun, "lean.h:262 closure m_fun");
CHECK(offsetof(lean_closure_object, m_arity), LOM_offArity, "lean.h:263 closure m_arity");
CHECK(sizeof(((lean_closure_object *)0)->m_arity), 2, "lean.h:263 m_arity is 16-bit");
CHECK(offsetof(lean_closure_object, m_num_fixed), LOM_offNumFixed, "lean.h:264 closure m_num_fixed");
CHECK(sizeof(((lean_closure_object *)0)->m_num_fixed), 2, "lean.h:264 m_num_fixed is 16-bit");
CHECK(offsetof(lean_closure_object, m_objs), LOM_closureObjsOff, "lean.h:265 closure m_objs");
CHECK(sizeof(lean_closure_object), LOM_closureObjsOff, "lean.h:260-266 sizeof(lean_closure_object)");
CHECK(WIDTH(lean_closure_object, m_fun), 8, "lean.h:262 m_fun is a word");
CHECK(WIDTH(lean_closure_object, m_objs[0]), 8, "lean.h:265 a capture is a word");
CHECK(LEAN_CLOSURE_MAX_ARGS, LOM_closureMaxArgs, "lean.h:48 LEAN_CLOSURE_MAX_ARGS");

/* The opaque kinds (`OpaqueKind.fixedSize`, `.slots`): `BodyAt`
   (Encodes.lean) reads the slots as consecutive words from offset 8,
   the header's size, and for a task a null m_imp after its one slot. */
CHECK(sizeof(lean_ref_object), LOM_fixedSize_ref, "lean.h:268-271 sizeof(lean_ref_object)");
CHECK(offsetof(lean_ref_object, m_value), LOM_hdrSize, "lean.h:270 ref m_value");
CHECK(LOM_slots_ref, 1, "lean.h:270 a ref's one slot, m_value");
CHECK(WIDTH(lean_ref_object, m_value), 8, "lean.h:270 ref m_value is a word");
CHECK(sizeof(lean_thunk_object), LOM_fixedSize_thunk, "lean.h:273-277 sizeof(lean_thunk_object)");
CHECK(offsetof(lean_thunk_object, m_value), LOM_hdrSize, "lean.h:275 thunk m_value");
CHECK(offsetof(lean_thunk_object, m_closure), LOM_hdrSize + 8, "lean.h:276 thunk m_closure");
CHECK(LOM_slots_thunk, 2, "lean.h:275-276 a thunk's two slots, m_value and m_closure");
CHECK(WIDTH(lean_thunk_object, m_value), 8, "lean.h:275 thunk m_value is a word");
CHECK(WIDTH(lean_thunk_object, m_closure), 8, "lean.h:276 thunk m_closure is a word");
CHECK(sizeof(lean_task_object), LOM_fixedSize_task, "lean.h:346-351 sizeof(lean_task_object)");
CHECK(offsetof(lean_task_object, m_value), LOM_hdrSize, "lean.h:348 task m_value");
CHECK(offsetof(lean_task_object, m_imp), LOM_hdrSize + 8 * LOM_slots_task, "lean.h:350 task m_imp");
CHECK(WIDTH(lean_task_object, m_value), 8, "lean.h:348 task m_value is a word");
CHECK(WIDTH(lean_task_object, m_imp), 8, "lean.h:350 task m_imp is a word");
CHECK(sizeof(lean_external_object), LOM_fixedSize_external, "lean.h:369-373 sizeof(lean_external_object)");
CHECK(LOM_slots_external, 0, "lean.h:371-372 an external object's m_class and m_data are not slots");
CHECK(LOM_tag_thunk, LeanThunk, "lean.h:135 OpaqueKind.thunk's tag");
CHECK(LOM_tag_task, LeanTask, "lean.h:136 OpaqueKind.task's tag");
CHECK(LOM_tag_ref, LeanRef, "lean.h:137 OpaqueKind.ref's tag");
CHECK(LOM_tag_external, LeanExternal, "lean.h:138 OpaqueKind.external's tag");

/* Sizes (lean.h:48-50). */
CHECK(LEAN_OBJECT_SIZE_DELTA, LOM_objectSizeDelta, "lean.h:49 LEAN_OBJECT_SIZE_DELTA");
CHECK(LEAN_MAX_SMALL_OBJECT_SIZE, LOM_maxSmallObjectSize, "lean.h:50 LEAN_MAX_SMALL_OBJECT_SIZE");
/* mimalloc.h:123-124, which lean.h includes (lean.h:34). */
CHECK(MI_SMALL_SIZE_MAX, LOM_miSmallSizeMax, "mimalloc.h:124 MI_SMALL_SIZE_MAX");

/* Scalars and counts. INT_MIN and INT_MAX are limits.h's (lean.h:16),
   the range of m_rc (lean.h:189). */
CHECK(LEAN_MAX_SMALL_NAT, LOM_maxSmallNat, "lean.h:1851 LEAN_MAX_SMALL_NAT");
CHECK(LEAN_MAX_SMALL_INT, LOM_maxSmallInt, "lean.h:2087 LEAN_MAX_SMALL_INT");
CHECK(LEAN_MIN_SMALL_INT, LOM_minSmallInt, "lean.h:2088 LEAN_MIN_SMALL_INT");
CHECK(INT_MIN, LOM_intMin, "lean.h:189 INT_MIN, the least m_rc");
CHECK(INT_MAX, LOM_intMax, "lean.h:189 INT_MAX, the greatest m_rc");
CHECK(LEAN_RC_STICKY, LOM_rcSticky, "lean.h:679 LEAN_RC_STICKY");
CHECK(LEAN_RC_STICKY_DROP, LOM_rcStickyDrop, "lean.h:680 LEAN_RC_STICKY_DROP");
CHECK(LEAN_RC_INC_MAX, LOM_rcIncMax, "lean.h:707 LEAN_RC_INC_MAX");
CHECK(LEAN_RC_STUCK_ST, LOM_rcStuckSt, "lean.h:716 LEAN_RC_STUCK_ST");

/* Not lean.h's, so not checked here: a big number's digit size and byte
   bound are `Init.Data.Nat.Big`'s (Layout.lean). scripts/layout-check.sh
   reports these separately. */
#define NOT_LEAN_H(n) \
    static const char *const not_lean_h_##n __attribute__((unused)) = "<<NOT_LEAN_H" #n ">>";
NOT_LEAN_H(LOM_bigDigitBytes)
NOT_LEAN_H(LOM_bigMaxBytes)
/* mimalloc's smallest block is its sources' (src/alloc/page-queue.c),
   not a macro of any header lean.h includes (Layout.lean). */
NOT_LEAN_H(LOM_miMinBlock)

/* The byte of `o`'s header at `off` (after a store through the struct). */
static unsigned byte_at(const lean_object *o, unsigned long long off) {
    unsigned char b[sizeof(lean_object)];
    __builtin_memcpy(b, o, sizeof b);
    return off < sizeof b ? b[off] : 0x100;
}

/* Each bit-field set to all ones. */
static void set_cs_sz(lean_object *o) { o->m_cs_sz = 0xffff; }
static void set_other(lean_object *o) { o->m_other = 0xff; }
static void set_tag(lean_object *o) { o->m_tag = 0xff; }

int main(void) {
    int bad = 0;
    /* The bit-fields (lean.h:190-192): each one alone set to all ones, the
       bytes it occupies are all ones and the others zero. */
#define FIELD(what, n, len, set) {what, "<<" #n "|" "run" ">>", n, len, set}
    struct { const char *name, *mark; unsigned long long off, len; void (*set)(lean_object *); } fields[] = {
        FIELD("lean.h:190 m_cs_sz", LOM_offCsSz, 2, set_cs_sz),
        FIELD("lean.h:191 m_other", LOM_offOther, 1, set_other),
        FIELD("lean.h:192 m_tag", LOM_offTag, 1, set_tag),
    };
    for (unsigned f = 0; f < sizeof fields / sizeof fields[0]; f++) {
        lean_object o;
        __builtin_memset(&o, 0, sizeof o);
        fields[f].set(&o);
        for (unsigned long long i = 0; i < sizeof o; i++) {
            unsigned want = i >= fields[f].off && i < fields[f].off + fields[f].len ? 0xff : 0;
            if (byte_at(&o, i) != want) {
                printf("layout: %s: byte %llu is %02x, not %02x\n", fields[f].name, i,
                        byte_at(&o, i), want);
                bad = 1;
            }
        }
    }
    /* m_cs_sz (lean.h:190) is little-endian, as `hdrBytes` reads it. */
    {
        lean_object o;
        __builtin_memset(&o, 0, sizeof o);
        o.m_cs_sz = 0x0201;
        if (byte_at(&o, LOM_offCsSz) != 1 || byte_at(&o, LOM_offCsSz + 1) != 2) {
            printf("layout: lean.h:190 m_cs_sz: 0x0201 is bytes %02x %02x\n", byte_at(&o, LOM_offCsSz),
                   byte_at(&o, LOM_offCsSz + 1));
            bad = 1;
        }
    }
    /* m_rc (lean.h:189), little-endian at offRc. */
    lean_object o;
    __builtin_memset(&o, 0, sizeof o);
    o.m_rc = 0x01020304;
    for (unsigned i = 0; i < 4; i++)
        if (byte_at(&o, LOM_offRc + i) != 4 - i) {
            printf("layout: lean.h:189 m_rc: byte %u is not %u\n", i, 4 - i); bad = 1;
        }
    if (!bad) printf("layout: lean.h's structs agree with LeanObjectModel.Layout\n");
    return bad;
}
