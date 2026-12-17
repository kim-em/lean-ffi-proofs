/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontendEmbed

/-!
# The `lean.h` smoke test

PLAN.md, *The packages*, `c`, *The `lean.h` smoke test*: `#include
<lean/lean.h>` with `-DNDEBUG` (`csrc/src/lean_h.c`), through `include_c`
in the pinned environment of the header lock (`csrc/lean.json`) at the
pinned toolchain, elaborates with no error: `include_c` fails the build
otherwise. `LeanFFICTests.Frozen` checks that it gives no warning either,
and holds the inline functions the specification library reads first. The
second half of the smoke test, that the layout lemmas still hold, comes
with those lemmas (milestone 2).
-/

namespace LeanFFIC

/-- `csrc/src/lean_h.c`, frozen: `lean.h` and the headers it includes. -/
noncomputable def leanH : LeanCFrontend.Embed.Included :=
  include_c "lean_h.c" using "../csrc/lean.json"

end LeanFFIC
