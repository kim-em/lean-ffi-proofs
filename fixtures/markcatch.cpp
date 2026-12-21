/*
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
*/
/* The contract fixtures' catching frame (fixtures/contracts.c's
   markcaught records): call `fn(arg)` and report whether a C++
   exception left it. `catch (...)` needs no C++ headers: the runtime's
   own C++ ABI (linked by leanc) unwinds to it. */
extern "C" int lom_catch(void (*fn)(void *), void *arg) {
    try {
        fn(arg);
        return 0;
    } catch (...) {
        return 1;
    }
}
