#!/usr/bin/env bash
# Self-test of scripts/audit_source.py: each probe must be rejected or
# accepted as stated.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
d=$(mktemp -d -p /var/tmp audit-selftest.XXXXXX); trap 'rm -rf "$d"' EXIT
hdr=$'/-\nCopyright (c) 2026 Lean FRO, LLC.\nReleased under the Apache License 2.0; see LICENSE and NOTICE.\n-/\n'
status=0
probe() {  # probe EXPECT NAME BODY: EXPECT is 0 (clean) or 1 (finding)
  printf '%s%s\n' "$hdr" "$3" > "$d/$2.lean"
  python3 -I scripts/audit_source.py "$d/$2.lean" >/dev/null; got=$?
  if [ "$got" != "$1" ]; then echo "audit self-test: $2 gave $got, expected $1"; status=1; fi
}
probe 1 sorry 'theorem t : True := by sorry'
probe 1 extern '@[extern "f"] def g := 1'
probe 1 native 'theorem t : 1 < 2 := by decide +native'
probe 1 nativeDecide 'theorem t : 1 < 2 := by native_decide'
probe 1 axiom 'axiom a : False'
probe 1 afterNested '/- outer /- inner -/ still comment -/ opaque x : Nat'
probe 0 nestedComment '/- outer /- inner -/ extern -/ def x := 1'
probe 1 inString 'def s := "sorry"'
probe 1 commentMarkerInString 'def s := "/-" def t : Nat := sorry -- "-/"'
probe 1 interpolation 'def s := s!"{(by decide +native : 1 < 2)}"'
probe 1 bvDecide 'theorem t (v : UInt8) : v &&& v = v := by bv_decide'
probe 1 setAutoImplicit 'set_option autoImplicit true in example : MissingType → MissingType := id'
probe 1 setRelaxed 'set_option relaxedAutoImplicit true'
probe 0 autoImplicitLike 'def autoImplicitly := 1'
probe 0 autoImplicitName 'def n : Lean.Name := `autoImplicit'
probe 1 setAutoImplicitQuoted 'set_option «autoImplicit» true'
probe 1 setAutoImplicitSplit $'set_option\n  autoImplicit true'
probe 1 bvDecideQ 'theorem t (v : UInt8) : v &&& v = v := by bv_decide?'
probe 1 nativeConfig 'example : 1 < 2 := by decide (config := { native := true })'
probe 0 unicodeCharLit "def c : Char × Nat := ⟨'\"', 1⟩"
probe 0 commentMarkerString 'def s := "/- not a comment" def t := 1'
probe 1 codeBetweenStrings 'def s := "/-" ++ (sorry : String) ++ "-/"'
probe 0 rawString 'def s := r#"a "-/" b"# def t := 1'
probe 0 charLit "def c := '\"'"' def d := 1'
probe 0 primedIdent "def h' := 1 def sorryish := h'"
printf 'def x := 1\n' > "$d/noheader.lean"
python3 -I scripts/audit_source.py "$d/noheader.lean" >/dev/null && { echo "audit self-test: missing header accepted"; status=1; }
printf '%s/- unterminated\n' "$hdr" > "$d/unterm.lean"
python3 -I scripts/audit_source.py "$d/unterm.lean" >/dev/null; [ $? = 2 ] || { echo "audit self-test: unterminated comment not an error"; status=1; }
# the copies in verif/ (`--port`): scanned in full, under their own header
phdr=$'/-\nCopied from leanprover/lean4 (https://github.com/leanprover/lean4), the file\n-/\n'
printf '%stheorem t : True := trivial\n' "$phdr" > "$d/port.lean"
python3 -I scripts/audit_source.py --port "$d/port.lean" >/dev/null || { echo "audit self-test: a clean port file rejected"; status=1; }
printf '%stheorem t (v : UInt8) : v &&& v = v := by\n  bv_decide\n' "$phdr" > "$d/portnative.lean"
python3 -I scripts/audit_source.py --port "$d/portnative.lean" >/dev/null && { echo "audit self-test: bv_decide in a port file accepted"; status=1; }
printf '%saxiom a : False\n' "$phdr" > "$d/portaxiom.lean"
python3 -I scripts/audit_source.py --port "$d/portaxiom.lean" >/dev/null && { echo "audit self-test: an axiom in a port file accepted"; status=1; }
python3 -I scripts/audit_source.py --port "$d/noheader.lean" >/dev/null && { echo "audit self-test: a port file without its header accepted"; status=1; }
python3 -I scripts/audit_source.py "$d/port.lean" >/dev/null && { echo "audit self-test: the port header accepted outside --port"; status=1; }
[ $status = 0 ] && echo "audit self-test: all probes behave"
exit $status
