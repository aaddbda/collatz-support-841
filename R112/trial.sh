#!/bin/bash
set -eu
ulimit -c 0
ulimit -v 2097152
export OMP_NUM_THREADS=6 OMP_STACKSIZE=2M MALLOC_ARENA_MAX=2
python3 -B weights.py "$3" "${7:-0}" | timeout 220 nice -n 10 ./search "$1" "$2" "$3" "$4" "$5" "$6"
