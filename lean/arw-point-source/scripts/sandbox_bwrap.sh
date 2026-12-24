#!/usr/bin/env bash
# Usage: scripts/sandbox_bwrap.sh OUTPUT
# `lake comparator` covers the home directories in its bubblewrap sandbox and binds back the folder it
# checks, and no other. This folder requires ../arw-thermodynamic and ../arw-stacks by path, the latter requires
# ../arw-density, and that one requires ../arw-monotonicity. OUTPUT becomes a `bwrap` that adds these four folders,
# read-only, to each sandbox that holds this folder. Lake starts it with an empty environment, so the paths are written into it.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
dep=$(cd "$here/../arw-stacks" && pwd -P)
dep2=$(cd "$here/../arw-density" && pwd -P)
dep3=$(cd "$here/../arw-monotonicity" && pwd -P)
dep4=$(cd "$here/../arw-thermodynamic" && pwd -P)
real=$(command -v "${COMPARATOR_BWRAP:-bwrap}") || { echo 'Missing command: bwrap (bubblewrap)' >&2; exit 1; }
{
  printf '#!/bin/bash\n'
  printf 'real=%q\nhere=%q\ndep=%q\ndep2=%q\ndep3=%q\ndep4=%q\n' "$real" "$here" "$dep" "$dep2" "$dep3" "$dep4"
  cat <<'WRAPPER'
args=() prev= holds= added=
for a in "$@"; do
  if [ "$prev" = --ro-bind ] && [ "$a" = "$here" ]; then holds=1; fi
  if [ "$a" = -- ] && [ -z "$added" ]; then
    if [ -n "$holds" ]; then args+=(--ro-bind "$dep" "$dep" --ro-bind "$dep2" "$dep2" --ro-bind "$dep3" "$dep3" --ro-bind "$dep4" "$dep4"); fi
    added=1
  fi
  args+=("$a")
  prev=$a
done
exec "$real" "${args[@]}"
WRAPPER
} > "$1"
chmod +x "$1"
