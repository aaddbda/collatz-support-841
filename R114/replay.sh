#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
exec 9<replay.sh
flock -n 9 || exit 75
ulimit -c 0
export LEAN_NUM_THREADS=2
case "${1:-}" in
  --from-export)
    sha256sum -c proof.sha256
    ;;
  '')
    test ! -e proof.ndjson || { echo 'Use a clean copy without proof.ndjson for source export.'; exit 1; }
    awk '/^MemAvailable:/ {ok=($2>=16777216)} END{exit !ok}' /proc/meminfo || exit 75
    bash ../R113/env.sh python3 -u ../R114/export114.py
    ;;
  *) exit 2 ;;
esac
prlimit --as=1073741824 -- python3 audit114.py
prlimit --as=536870912 -- python3 numeric114.py
if [[ ${1:-} == --from-export ]]; then
  python3 -u check114.py
else
  bash ../R113/env.sh python3 -u ../R114/check114.py
fi
