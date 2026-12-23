#!/usr/bin/env bash
# Build the comparator tools at pinned commits into the directory given as argument.
# Needs git, elan, cargo and go.
set -euo pipefail
dest=$(mkdir -p "${1:?usage: build_comparator_tools.sh DIR}" && cd "$1" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
# Each tool is built with its own toolchain: drop what a surrounding `lake env` would impose.
unset LD_LIBRARY_PATH LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_GITHASH LEAN_AR LEAN_CC LEAN
unset LAKE LAKE_HOME ELAN_TOOLCHAIN

fetch() { # url commit directory
  git clone -q "$1" "$dest/$3"
  git -C "$dest/$3" checkout -q "$2"
}

fetch https://github.com/leanprover/comparator 575674928e239f5bc452aab72d1dd7b0f1326494 comparator
fetch https://github.com/leanprover/lean4export 4e7915201d3f9f04470d9eae002fa695f7cdc589 lean4export
fetch https://github.com/ammkrn/nanoda_lib 6ae1f0cd962f081f6c423454c5da729d841236a7 nanoda_lib
fetch https://github.com/Zouuup/landrun 811cfff51ceaf3d9843708aa6d22e9b84ccac8b4 landrun

cmp "$dest/lean4export/lean-toolchain" "$(dirname "$0")/../lean-toolchain" \
  || { echo 'lean4export and the project use different toolchains' >&2; exit 1; }

(cd "$dest/comparator" && lake build)
(cd "$dest/lean4export" && lake build)
(cd "$dest/nanoda_lib" && cargo +stable build --release)
(cd "$dest/landrun" && CGO_ENABLED=0 go build -o "$dest/landrun/landrun" ./cmd/landrun)

cat <<OUT
export COMPARATOR_BIN=$dest/comparator/.lake/build/bin/comparator
export COMPARATOR_LEAN4EXPORT=$dest/lean4export/.lake/build/bin/lean4export
export COMPARATOR_NANODA=$dest/nanoda_lib/target/release/nanoda_bin
export COMPARATOR_LANDRUN=$dest/landrun/landrun
OUT
