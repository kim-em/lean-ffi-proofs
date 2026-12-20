# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The rename of kim-em/lean-ffi-proofs's `core` package to
# kim-em/lean-object-model, for downstream code. Apply with GNU sed
# (`\b` is a GNU extension), for example
#
#   git ls-files '*.lean' 'lakefile*' lake-manifest.json | xargs sed -i -f rename-from-leanffi.sed
#
# It renames the Lake package, the libraries and module prefixes, and the
# namespace (`LeanFFI.LeanRepr` and every other `LeanFFI.` name, and the
# names the `deriving LeanRepr` handler generates, which follow them).
# It leaves names that merely contain these words, such as a local
# `pinnedLeanFFICore`, and the C side's `LeanFFIC`, `LeanFFICTests` and
# `leanffi_c` (now in kim-em/lean-c-ffi-proofs), alone.
#
# Not done here: a Lake `require` of the old repository names its URL
# and the `core` subdirectory, which no longer exists (the package is at
# the repository root). Change, by hand,
#   require leanffi_core from git "https://github.com/kim-em/lean-ffi-proofs" @ "REV" / "core"
# to
#   require lean_object_model from git "https://github.com/kim-em/lean-object-model" @ "REV"
# and then run `lake update lean_object_model`.
#
# Longest names first, so that the prefixes do not rewrite them.
s/\bleanffi_core\b/lean_object_model/g
s/\bLeanFFICoreTests\b/LeanObjectModelTests/g
s/\bLeanFFICore\b/LeanObjectModel/g
s/\bLeanFFIDeriveTypes\b/LeanObjectModelDeriveTypes/g
s/\bLeanFFIDerive\b/LeanObjectModelDerive/g
s/\bLeanFFI\b/LeanObjectModel/g
