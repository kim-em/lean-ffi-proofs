# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The package has no dependencies (PLAN.md, *The package*), so in
particular never a C one: the C side lives in kim-em/lean-c-ffi-proofs,
which depends on this repository, not the other way round.

Usage: python3 -I scripts/no-dependencies.py [--self-test] ROOT  (Python 3.11 or later)

Fails (exit 1) unless the Lake manifest ROOT/lake-manifest.json has an
empty `packages` list, ROOT/lakefile.toml, parsed as TOML, has no
`require` field (in whatever spelling: `[[require]]`, `[["require"]]`,
an inline `require = [...]`), and there is no ROOT/lakefile.lean. With
`--self-test`, checks instead that copies of ROOT's files with a
package, with each spelling of a require, and with a `lakefile.lean`
are each rejected.
"""
import json
import os
import shutil
import sys
import tempfile

if sys.version_info < (3, 11):
    sys.exit("no-dependencies: needs Python 3.11 or later (tomllib)")
import tomllib  # noqa: E402


def check(root):
    bad = []
    with open(os.path.join(root, "lake-manifest.json")) as f:
        pkgs = json.load(f).get("packages")
    if pkgs != []:
        names = [p.get("name") for p in pkgs] if isinstance(pkgs, list) else pkgs
        bad.append(f"lake-manifest.json lists packages: {names}")
    with open(os.path.join(root, "lakefile.toml"), "rb") as f:
        config = tomllib.load(f)
    if "require" in config:
        bad.append(f"lakefile.toml requires: {config['require']}")
    if os.path.exists(os.path.join(root, "lakefile.lean")):
        bad.append("there is a lakefile.lean")
    return bad


def self_test(root):
    def copy(d):
        for n in ("lake-manifest.json", "lakefile.toml"):
            shutil.copy(os.path.join(root, n), os.path.join(d, n))

    def package(d):
        p = os.path.join(d, "lake-manifest.json")
        m = json.load(open(p))
        m["packages"] = [{"name": "lean_c_ffi_proofs", "type": "git"}]
        json.dump(m, open(p, "w"))

    def requirer(text, top=False):
        def mutate(d):
            p = os.path.join(d, "lakefile.toml")
            old = open(p).read()
            open(p, "w").write(text + old if top else old + text)
        return mutate

    def lean_config(d):
        open(os.path.join(d, "lakefile.lean"), "w").write("import Lake\n")

    status = 0
    with tempfile.TemporaryDirectory(dir="/var/tmp") as base:
        d = os.path.join(base, "unchanged"); os.mkdir(d); copy(d)
        if check(d):
            print("no-dependencies self-test: the unchanged copy was rejected"); status = 1
        cases = (("package", package),
                 ("[[require]]", requirer('\n[[require]]\nname = "lean_c_ffi_proofs"\n')),
                 ('[["require"]]', requirer('\n[["require"]]\nname = "lean_c_ffi_proofs"\n')),
                 ("inline require", requirer('require = [{ name = "lean_c_ffi_proofs" }]\n', top=True)),
                 ("lakefile.lean", lean_config))
        for name, mutate in cases:
            d = os.path.join(base, name); os.mkdir(d); copy(d); mutate(d)
            if not check(d):
                print(f"no-dependencies self-test: a {name} was accepted"); status = 1
    if status == 0:
        print("no-dependencies self-test: a package, three spellings of a require and a lakefile.lean are reported")
    return status


def main(argv):
    args = argv[1:]
    if args[:1] == ["--self-test"]:
        return self_test(args[1]) if len(args) == 2 else 2
    if len(args) != 1:
        print(__doc__.strip()); return 2
    bad = check(args[0])
    for b in bad:
        print(f"no-dependencies: {b}")
    if not bad:
        print("no-dependencies: the package has no dependencies")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
