#!/usr/bin/env bash
# Usage: scripts/sandbox_bwrap.sh OUTPUT
# `lake comparator` covers the home directories in its bubblewrap sandbox and binds back the folder it
# checks, and no other. This folder requires other folders of the repository by path. OUTPUT becomes a `bwrap`
# that adds these folders, read-only, to each sandbox that holds this folder. Lake starts it with an empty
# environment, so the paths are written into it.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
deps=()
for n in sandpile-point-source arw-spread critical-densities arw-point-source arw-stacks arw-thermodynamic arw-density arw-monotonicity arw-paired-d1; do
  deps+=("$(cd "$here/../$n" && pwd -P)")
done
real=$(command -v "${COMPARATOR_BWRAP:-bwrap}") || { echo 'Missing command: bwrap (bubblewrap)' >&2; exit 1; }
{
  printf '#!/bin/bash\n'
  printf 'real=%q\nhere=%q\n' "$real" "$here"
  printf 'deps=('; printf ' %q' "${deps[@]}"; printf ' )\n'
  cat <<'WRAPPER'
args=() prev= holds= added=
for a in "$@"; do
  if [ "$prev" = --ro-bind ] && [ "$a" = "$here" ]; then holds=1; fi
  if [ "$a" = -- ] && [ -z "$added" ]; then
    if [ -n "$holds" ]; then for d in "${deps[@]}"; do args+=(--ro-bind "$d" "$d"); done; fi
    added=1
  fi
  args+=("$a")
  prev=$a
done
exec "$real" "${args[@]}"
WRAPPER
} > "$1"
chmod +x "$1"
