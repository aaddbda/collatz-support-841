#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -v 2097152
export OPENBLAS_NUM_THREADS=1
d=$(mktemp -d)
cp trial.sh weights.py "$d/"
g++ -O3 -std=c++17 -fopenmp search.cpp -o "$d/search"
(cd "$d"; bash trial.sh 11 6 841 50 2 1) | cmp - k11.log
cmp "$d/labels.bin" k11.bin
python3 -B verify.py "$d/labels.bin" 11 6 841 2 1 | cmp - check11.log
sha256sum -c labels.sha256
python3 -c 'import shutil,sys;shutil.rmtree(sys.argv[1])' "$d"
