#!/usr/bin/env bash
# Usage: scripts/sandbox_bwrap.sh OUTPUT
# `lake comparator` covers the home directories in its bubblewrap sandbox and binds back the folder it
# checks, and no other. This folder requires other folders of the repository by path, directly or through them. OUTPUT
# becomes a `bwrap` that adds these ten folders, read-only, to each sandbox that holds this folder. Lake starts it with an
# empty environment, so the paths are written into it.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
binds=()
for d in arw-stacks arw-density arw-monotonicity arw-thermodynamic arw-point-source \
         arw-spread sandpile-spread sandpile-point-source critical-densities arw-paired-d1; do
  dep=$(cd "$here/../$d" && pwd -P)
  binds+=(--ro-bind "$dep" "$dep")
done
real=$(command -v "${COMPARATOR_BWRAP:-bwrap}") || { echo 'Missing command: bwrap (bubblewrap)' >&2; exit 1; }
{
  printf '#!/bin/bash\n'
  printf 'real=%q\nhere=%q\n' "$real" "$here"
  printf 'binds=('; printf ' %q' "${binds[@]}"; printf ' )\n'
  cat <<'WRAPPER'
args=() prev= holds= added=
for a in "$@"; do
  if [ "$prev" = --ro-bind ] && [ "$a" = "$here" ]; then holds=1; fi
  if [ "$a" = -- ] && [ -z "$added" ]; then
    if [ -n "$holds" ]; then args+=("${binds[@]}"); fi
    added=1
  fi
  args+=("$a")
  prev=$a
done
exec "$real" "${args[@]}"
WRAPPER
} > "$1"
chmod +x "$1"
