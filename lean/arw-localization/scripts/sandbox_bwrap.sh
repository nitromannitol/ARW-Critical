#!/usr/bin/env bash
# Usage: scripts/sandbox_bwrap.sh OUTPUT
# `lake comparator` covers the home directories in its bubblewrap sandbox and binds back the folder it
# checks, and no other. This folder requires ../arw-spread, ../arw-point-source, ../arw-thermodynamic and ../arw-stacks by path,
# the last one requires ../arw-density, and that one requires ../arw-monotonicity. OUTPUT becomes a `bwrap` that adds these six folders,
# read-only, to each sandbox that holds this folder. Lake starts it with an empty environment, so the paths are written into it.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
dep=$(cd "$here/../arw-stacks" && pwd -P)
dep2=$(cd "$here/../arw-density" && pwd -P)
dep3=$(cd "$here/../arw-monotonicity" && pwd -P)
dep4=$(cd "$here/../arw-thermodynamic" && pwd -P)
dep5=$(cd "$here/../arw-point-source" && pwd -P)
dep6=$(cd "$here/../arw-spread" && pwd -P)
real=$(command -v "${COMPARATOR_BWRAP:-bwrap}") || { echo 'Missing command: bwrap (bubblewrap)' >&2; exit 1; }
{
  printf '#!/bin/bash\n'
  printf 'real=%q\nhere=%q\ndep=%q\ndep2=%q\ndep3=%q\ndep4=%q\ndep5=%q\ndep6=%q\n' "$real" "$here" "$dep" "$dep2" "$dep3" "$dep4" "$dep5" "$dep6"
  cat <<'WRAPPER'
args=() prev= holds= added=
for a in "$@"; do
  if [ "$prev" = --ro-bind ] && [ "$a" = "$here" ]; then holds=1; fi
  if [ "$a" = -- ] && [ -z "$added" ]; then
    if [ -n "$holds" ]; then args+=(--ro-bind "$dep" "$dep" --ro-bind "$dep2" "$dep2" --ro-bind "$dep3" "$dep3" --ro-bind "$dep4" "$dep4" --ro-bind "$dep5" "$dep5" --ro-bind "$dep6" "$dep6"); fi
    added=1
  fi
  args+=("$a")
  prev=$a
done
exec "$real" "${args[@]}"
WRAPPER
} > "$1"
chmod +x "$1"
