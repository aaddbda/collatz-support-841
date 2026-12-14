#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
exec 9<replay.sh
flock -n 9 || exit 75
export SLOT=0
[[ ${JOBS:-3} =~ ^[1-5]$ ]] || exit 2
compile(){
 local m=$1
 echo "Checking $m"
 bash lean.sh -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
 if grep -E 'sorryAx|error:|warning:' "$m.log"; then exit 1; fi
}
(cd ../R112 && grep ' k11.bin$' labels.sha256 | sha256sum -c -)
case "${1:-}" in
  '')
    for m in Pack Table Check Range Local Step Tree Entry Support Bridge Statements113; do compile "$m"; done
    python3 -B ranges.py
    seq 0 55 | xargs -P "${JOBS:-3}" -n 1 bash -ec 'm=$(printf "Rows%02d" "$1"); SLOT="$(( $1 + 1 ))" bash lean.sh -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { tail "$m.log"; exit 255; }; echo "$m checked"' bash ;;
  --link) ;;
  *) exit 2 ;;
esac
python3 -B audit.py
compile Verified
compile Final113
grep 'axioms' Final113.log
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' Final113.log)" = 3
grep -Fq "'Support113.checked' depends on axioms: [propext, Quot.sound]" Final113.log
echo 'R113 passed'
