#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
project=${R113_PROJECT:-$src}
cd "$project"
cmp "$src/lean-toolchain" lean-toolchain
cmp "$src/lake-manifest.json" lake-manifest.json
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH="$src:$(lake env printenv LEAN_PATH)"
export PATH="$(lean --print-prefix)/bin:$PATH"
cd "$src"
exec "$@"
