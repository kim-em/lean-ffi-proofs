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
[ $status = 0 ] && echo "audit self-test: all probes behave"
exit $status
