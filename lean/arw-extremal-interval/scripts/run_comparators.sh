#!/usr/bin/env bash
# Check that the theorems proved from the library are the ones stated in the challenge.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=palomar
case "${1:-}" in
  ''|--palomar) ;;
  --pinned) mode=pinned ;;
  --help) cat <<'USAGE'
Usage: scripts/run_comparators.sh [--palomar | --pinned]

--palomar (default) uses the `lake comparator` and the NanoDa bundled with the pinned toolchain;
it needs bubblewrap. --pinned runs a separately built leanprover/comparator: set COMPARATOR_BIN,
COMPARATOR_LANDRUN, COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA to the executables.
USAGE
    exit 0 ;;
  *) echo "Unknown option: $1" >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
prefix=$(lean --print-prefix)
config="$work/comparator.json"
python3 - ArwExtremalIntervalAudit/comparator.json "$config" "$mode" "$prefix" <<'PY'
import json
import sys
source, target, mode, prefix = sys.argv[1:]
config = json.load(open(source))
if set(config['permitted_axioms']) != {'propext', 'Classical.choice', 'Quot.sound'}:
    sys.exit('only the three standard axioms may be permitted')
if len(config['theorem_names']) != 3:
    sys.exit('three theorems expected')
if mode == 'palomar':
    config.pop('enable_nanoda', None)
    config['external_kernels'] = {'nanoda': [f'{prefix}/bin/nanoda_bin']}
else:
    config['enable_nanoda'] = True
json.dump(config, open(target, 'w'), indent=2)
PY
unset LEAN_PATH
lake build ArwExtremalIntervalAudit
if [ "$mode" = palomar ]; then
  command -v bwrap >/dev/null || { echo 'Missing command: bwrap (bubblewrap)' >&2; exit 1; }
  # the sandbox must also read the libraries this folder requires by path
  ./scripts/sandbox_bwrap.sh "$work/bwrap"
  COMPARATOR_BWRAP="$work/bwrap" lake comparator --config "$config" 2>&1 | tee "$work/log"
else
  lake env "${COMPARATOR_BIN:?set COMPARATOR_BIN}" "$config" 2>&1 | tee "$work/log"
fi
grep -Fxq 'Your solution is okay!' "$work/log" || { echo 'Comparator FAILED' >&2; exit 1; }
echo 'Comparator passed.'
