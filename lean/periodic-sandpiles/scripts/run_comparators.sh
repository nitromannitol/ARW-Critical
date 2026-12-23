#!/usr/bin/env bash
# Check, with leanprover/comparator and the NanoDa kernel, that the theorems proved from the libraries are the ones
# stated in the challenges. Set COMPARATOR_BIN, COMPARATOR_LANDRUN, COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA
# (scripts/build_comparator_tools.sh prints them). Needs a checkout with the Mathlib cache (lake exe cache get).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
unset LEAN_PATH
: "${COMPARATOR_BIN:?}" "${COMPARATOR_LANDRUN:?}" "${COMPARATOR_LEAN4EXPORT:?}" "${COMPARATOR_NANODA:?}"
export COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA

# The comparison is only as good as its configuration: theorem names, modules and axioms are fixed here too.
python3 -I - <<'PY'
import json
expected = {
    'ball': ['Audit.ball'],
    'growth': ['Audit.family', 'Audit.allUnitBoundary', 'Audit.squareExample'],
}
for name, theorems in expected.items():
    config = json.load(open(f'Audit/{name}-comparator.json'))
    want = {
        'challenge_module': f'Audit.{name.capitalize()}Challenge',
        'solution_module': f'Audit.{name.capitalize()}Solution',
        'theorem_names': theorems,
        'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'enable_nanoda': True,
    }
    if config != want:
        raise SystemExit(f'unexpected comparator configuration for {name}')
PY

log_dir=.lake/comparator-logs
mkdir -p "$log_dir"
for name in ball growth; do
  lake env "$COMPARATOR_BIN" "Audit/$name-comparator.json" 2>&1 | tee "$log_dir/$name.log"
  grep -Fxq 'Your solution is okay!' "$log_dir/$name.log" || { echo "COMPARATOR FAILED: $name" >&2; exit 1; }
done
echo 'COMPARATOR OK'
