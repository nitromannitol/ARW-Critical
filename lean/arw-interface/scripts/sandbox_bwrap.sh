#!/usr/bin/env bash
# Usage: scripts/sandbox_bwrap.sh OUTPUT
# `lake comparator` covers the home directories in its bubblewrap sandbox and binds back the folder it
# checks, and no other. This folder requires ../arw-hyperuniformity-d1 by path, that one requires
# ../arw-stacks, that one ../arw-density, and that one ../arw-monotonicity. OUTPUT becomes a `bwrap`
# that adds these four folders, read-only, to each sandbox that holds this folder. Lake starts it with
# an empty environment, so the paths are written into it.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
dep1=$(cd "$here/../arw-hyperuniformity-d1" && pwd -P)
dep2=$(cd "$here/../arw-stacks" && pwd -P)
dep3=$(cd "$here/../arw-density" && pwd -P)
dep4=$(cd "$here/../arw-monotonicity" && pwd -P)
real=$(command -v "${COMPARATOR_BWRAP:-bwrap}") || { echo 'Missing command: bwrap (bubblewrap)' >&2; exit 1; }
{
  printf '#!/bin/bash\n'
  printf 'real=%q\nhere=%q\n' "$real" "$here"
  printf 'deps=(%q %q %q %q)\n' "$dep1" "$dep2" "$dep3" "$dep4"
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
