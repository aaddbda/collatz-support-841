#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
awk '/^MemAvailable:/ {ok=($2>=12582912)} END{exit !ok}' /proc/meminfo || exit 75
export MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=2
exec flock -n "$PWD/.slot${SLOT:-0}" /usr/bin/time -f "peak_KiB=%M seconds=%e exit=%x" timeout -k 4s 300 nice -n 10 prlimit --as=8589934592:8589934592 -- bash ./env.sh bash -ec '
 cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH"
 shift
 exec lean -s16384 -j2 -M3500 -T500000 "$@"' bash "$PWD" "$@"
