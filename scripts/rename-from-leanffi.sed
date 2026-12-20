# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The rename of kim-em/lean-ffi-proofs's `core` package to
# kim-em/lean-object-model, for downstream code. An extended regular
# expression script (`sed -E`, GNU or BSD sed). Apply it to every
# tracked file that mentions the old names, for example
#
#   files() { git grep --no-color -Ilz "$@" -E 'LeanFFI|leanffi_core' -- ':!*rename-from-leanffi.sed'; }
#   { files; files --untracked; } | LC_ALL=C sort -zu |
#     xargs -0 env LC_ALL=C.UTF-8 sed -i -E -f /PATH/TO/rename-from-leanffi.sed --
#
# with GNU sed, or with BSD sed (macOS), whose `-i` takes a suffix:
#
#   { files; files --untracked; } | LC_ALL=C sort -zu |
#     xargs -0 env LC_ALL=en_US.UTF-8 sed -i '' -E -f /PATH/TO/rename-from-leanffi.sed --
#
# (`-I` skips binary files, `--no-color` keeps escapes out of the names; the plain `git grep` lists every tracked
# file, ignore rules notwithstanding, and `--untracked` adds untracked
# files, such as locally generated Lake manifests, that are not ignored;
# pass ignored untracked ones explicitly; the pathspec keeps a copy of
# this script out of its own rewrite, and it is best kept outside the
# checkout). Run it in an installed UTF-8 locale, so that `[:alnum:]` includes non-ASCII
# letters: `C.UTF-8` on Linux, `en_US.UTF-8` on macOS, or another that
# `locale -a` lists. If the locale is not installed, sed falls back to
# the C locale and renames, for instance, `LeanFFIβ`.
# It is a textual rewrite: review its diff.
#
# It renames:
# - the Lake package `leanffi_core` to `lean_object_model`, and paths
#   into its checkout, `.lake/packages/leanffi_core/core/...`, to
#   `.lake/packages/lean_object_model/...` (the package is now at the
#   repository root);
# - the libraries `LeanFFICore`, `LeanFFICoreTests` and `LeanFFIDerive`
#   to `LeanObjectModel`, `LeanObjectModelTests` and
#   `LeanObjectModelDerive`, with their module prefixes;
# - the namespace `LeanFFI` to `LeanObjectModel` (`LeanFFI.LeanRepr` and
#   every other `LeanFFI.` name, and the names the `deriving LeanRepr`
#   handler generates, which follow them).
# Each is renamed only as a whole Lean identifier component: a name that
# merely contains one, such as a local `pinnedLeanFFICore`, `LeanFFI'`,
# `LeanFFI₁` or `leanffiCore`, is left alone, as are the C side's `LeanFFIC`,
# `LeanFFICTests` and `leanffi_c` (now in kim-em/lean-c-ffi-proofs).
#
# Only for code whose `LeanFFI` names are all this package's, such as
# asm_extern's. kim-em/lean-c-ffi-proofs keeps its own definitions in the
# namespace `LeanFFI` (`LeanFFI.LeanCImplements`, `LeanFFI.LeanFnSpec`,
# `LeanFFI.LeanEnv`, in its `bridge/`): code that also uses those must
# keep them, so there apply the namespace rule by hand, name by name, or
# restore those names after the rewrite.
#
# Not done here, by hand:
# - A Lake `require` of the old repository names its URL, a revision
#   from before the split, and the `core` subdirectory, which no longer
#   exists. Change
#     require leanffi_core from git "https://github.com/kim-em/lean-ffi-proofs" @ "OLDREV" / "core"
#   to
#     require lean_object_model from git "https://github.com/kim-em/lean-object-model" @ "NEWREV"
#   where NEWREV is a commit of kim-em/lean-object-model that contains
#   the split (the old revisions have the package under `core/`).
# - Apply the script to the `lake-manifest.json` files too (the command
#   above does), so that each names `lean_object_model`; then run
#   `lake update lean_object_model` in every workspace that uses the
#   dependency (directly or inherited) and has its own manifest listing
#   it, in dependency order (skip workspaces that do not use it, such as
#   asm_extern's `tests/image-fixture/samelib`): the root first, then each workspace
#   only after every workspace it inherits the dependency from (in
#   asm_extern: the root, then `mathlib`, then `Challenge`, which
#   inherits from both). An update run before one of its sources can
#   take that source's stale entry, and one run on a manifest that still
#   says `leanffi_core` fails with an unknown package. A workspace that
#   inherits the dependency but whose manifest has no entry for it yet,
#   or has no manifest, takes a plain `lake update` instead.
# - Documentation that records the pin: the old repository, revision
#   and `core/` subdirectory (in asm_extern, the pin table of
#   `DEPENDENCIES.md`, which its trust manual,
#   `manual/Manual/Trust.lean`, points to). The script renames only the
#   package name there.
# - Other paths into the dependency's checkout under `core/` (beyond the
#   `.lake/packages/leanffi_core/core` prefix above, which is rewritten
#   only where `core` is followed by `/`, the end of the line, a space, a
#   quote or `)`, `}`, `]`, `,`, `;`, `:`) lose that directory.
# - A name right before a closing `'` (`'core/LeanFFICore'`,
#   `"leanffi_core'"`) is left alone, since there `'` can be a Lean
#   prime (`LeanFFI'`); rename it by hand. A name right after an opening
#   `'`, outside an identifier, is renamed (`'leanffi_core'` in TOML or
#   shell, `'LeanFFICore:static'`, `'LeanFFICore/*.lean'`).
# - Review what the boundaries cannot see: Lean's letterlike symbols
#   outside `[:alnum:]` (`LeanFFI℘` is one Lean identifier, and is
#   renamed), and escaped components (`«LeanFFI.helper»` is one
#   component, and is renamed).
#
# Each rule matches a name between characters that cannot continue a
# Lean identifier (letters, digits, `_`, `'`, `!`, `?`, and the
# subscripts Lean allows); the checkout-path rule, first, matches between
# path boundaries. Each runs twice,
# since one character between two occurrences can serve as the boundary
# of only one of them per pass. Longest names first, so that the
# prefixes do not rewrite them.
s#(^|[][[:space:]/'"`=:({,;<>|&]|:-|\$\{[[:alnum:]_]+:?[-=?+])\.lake/packages/leanffi_core/core(/|$|[][:space:]'"`)},;:<>|&])#\1.lake/packages/lean_object_model\2#g
s#(^|[][[:space:]/'"`=:({,;<>|&]|:-|\$\{[[:alnum:]_]+:?[-=?+])\.lake/packages/leanffi_core/core(/|$|[][:space:]'"`)},;:<>|&])#\1.lake/packages/lean_object_model\2#g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])leanffi_core([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1lean_object_model\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])leanffi_core([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1lean_object_model\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFICoreTests([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModelTests\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFICoreTests([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModelTests\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFICore([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFICore([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFIDeriveTypes([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModelDeriveTypes\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFIDeriveTypes([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModelDeriveTypes\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFIDerive([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModelDerive\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFIDerive([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModelDerive\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFI([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])LeanFFI([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1LeanObjectModel\2/g
# Names quoted on both sides by `'`, the quotes themselves between
# non-identifier characters.
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'leanffi_core'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'lean_object_model'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'leanffi_core'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'lean_object_model'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICoreTests'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelTests'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICoreTests'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelTests'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICore'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICore'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDeriveTypes'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDeriveTypes'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDeriveTypes'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDeriveTypes'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDerive'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDerive'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDerive'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDerive'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFI'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel'\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFI'([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel'\2/g
# A name right after an opening `'` (itself after a non-identifier
# character) and before a non-identifier character: `'LeanFFICore:static'`,
# `'LeanFFICore/*.lean'`.
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'leanffi_core([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'lean_object_model\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'leanffi_core([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'lean_object_model\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICoreTests([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelTests\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICoreTests([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelTests\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICore([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFICore([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDeriveTypes([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDeriveTypes\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDeriveTypes([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDeriveTypes\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDerive([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDerive\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFIDerive([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModelDerive\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFI([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])'LeanFFI([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1'LeanObjectModel\2/g
# A name after Lean's prefix `!` (negation, possibly repeated), the
# first `!` after a non-identifier character: `!LeanFFI.flag`,
# `!!LeanFFI.flag`, `true &&!LeanFFI.flag`. (`foo!LeanFFI` is one
# identifier, and is left alone.)
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)leanffi_core([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2lean_object_model\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)leanffi_core([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2lean_object_model\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFICoreTests([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModelTests\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFICoreTests([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModelTests\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFICore([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModel\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFICore([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModel\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFIDeriveTypes([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModelDeriveTypes\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFIDeriveTypes([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModelDeriveTypes\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFIDerive([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModelDerive\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFIDerive([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModelDerive\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFI([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModel\3/g
s/(^|[^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ])(!+)LeanFFI([^[:alnum:]_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥᵦᵧᵨᵩᵪⱼ]|$)/\1\2LeanObjectModel\3/g
