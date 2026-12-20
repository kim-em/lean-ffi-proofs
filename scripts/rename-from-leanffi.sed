# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The rename of kim-em/lean-ffi-proofs's `core` package to
# kim-em/lean-object-model, for downstream code. An extended regular
# expression script (`sed -E`, GNU or BSD sed). Apply it to every
# tracked file that mentions the old names, for example
#
#   git grep -lz -E 'LeanFFI|leanffi_core' | xargs -0 sed -i -E -f rename-from-leanffi.sed --
#
# (BSD sed spells in-place editing `-i ''`). It is a textual rewrite:
# review its diff.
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
# merely contains one, such as a local `pinnedLeanFFICore`, `LeanFFI'` or
# `leanffiCore`, is left alone, as are the C side's `LeanFFIC`,
# `LeanFFICTests` and `leanffi_c` (now in kim-em/lean-c-ffi-proofs).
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
# - Then run `lake update lean_object_model` in every workspace with its
#   own `lake-manifest.json` (nested test projects included), rather than
#   editing the manifests by hand.
# - Other paths into the dependency's checkout under `core/` (beyond the
#   `.lake/packages/leanffi_core/core` prefix above) lose that directory.
#
# Each rule matches a name between characters that cannot continue a
# Lean identifier (letters, digits, `_`, `'`, `!`, `?`). It runs twice,
# since one character between two occurrences can serve as the boundary
# of only one of them per pass. Longest names first, so that the
# prefixes do not rewrite them.
s#packages/leanffi_core/core([^[:alnum:]_'!?]|$)#packages/lean_object_model\1#g
s/(^|[^[:alnum:]_'!?])leanffi_core([^[:alnum:]_'!?]|$)/\1lean_object_model\2/g
s/(^|[^[:alnum:]_'!?])leanffi_core([^[:alnum:]_'!?]|$)/\1lean_object_model\2/g
s/(^|[^[:alnum:]_'!?])LeanFFICoreTests([^[:alnum:]_'!?]|$)/\1LeanObjectModelTests\2/g
s/(^|[^[:alnum:]_'!?])LeanFFICoreTests([^[:alnum:]_'!?]|$)/\1LeanObjectModelTests\2/g
s/(^|[^[:alnum:]_'!?])LeanFFICore([^[:alnum:]_'!?]|$)/\1LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?])LeanFFICore([^[:alnum:]_'!?]|$)/\1LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?])LeanFFIDeriveTypes([^[:alnum:]_'!?]|$)/\1LeanObjectModelDeriveTypes\2/g
s/(^|[^[:alnum:]_'!?])LeanFFIDeriveTypes([^[:alnum:]_'!?]|$)/\1LeanObjectModelDeriveTypes\2/g
s/(^|[^[:alnum:]_'!?])LeanFFIDerive([^[:alnum:]_'!?]|$)/\1LeanObjectModelDerive\2/g
s/(^|[^[:alnum:]_'!?])LeanFFIDerive([^[:alnum:]_'!?]|$)/\1LeanObjectModelDerive\2/g
s/(^|[^[:alnum:]_'!?])LeanFFI([^[:alnum:]_'!?]|$)/\1LeanObjectModel\2/g
s/(^|[^[:alnum:]_'!?])LeanFFI([^[:alnum:]_'!?]|$)/\1LeanObjectModel\2/g
