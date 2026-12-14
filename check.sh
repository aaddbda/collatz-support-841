#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
sha256sum --quiet -c SHA256SUMS
case "${1:-quick}" in
 quick) prlimit --as=536870912 -- python3 -B R114/numeric114.py ;;
 generate) bash R112/regenerate.sh ;;
 build) bash R113/replay.sh ;;
 export)
  bash R113/env.sh python3 -u ../R114/export114.py
  (cd R114; sha256sum -c proof.sha256)
  ;;
 audit)
  (cd R114; sha256sum -c proof.sha256)
  prlimit --as=1073741824 -- python3 -B R114/audit114.py ;;
 dual)
  export ELAN_TOOLCHAIN="$(cat R113/lean-toolchain)"
  if command -v lean >/dev/null; then export PATH="$(lean --print-prefix)/bin:$PATH"; fi
  bash R114/replay.sh --from-export ;;
 *) echo 'Use quick, generate, build, export, audit or dual.' >&2; exit 2 ;;
esac
