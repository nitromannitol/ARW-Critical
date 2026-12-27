#!/bin/bash
# Run leanprover/comparator (Lean kernel replay and nanoda) on the pair of AlternatingSpinnersAudit/.
# Build it first: `lake build AlternatingSpinners AlternatingSpinnersAudit`.
# The tools are found through COMPARATOR_BIN, COMPARATOR_LANDRUN, COMPARATOR_LEAN4EXPORT and COMPARATOR_NANODA.
# Exit 0 only if the comparator prints `Your solution is okay!` and nanoda accepts the solution.
set -u
cd "$(dirname "$0")/.."
: "${COMPARATOR_BIN:=$HOME/tools/comparator/.lake/build/bin/comparator}"
: "${COMPARATOR_LANDRUN:=$HOME/tools/bin/landrun}"
: "${COMPARATOR_LEAN4EXPORT:=$HOME/tools/lean4export/.lake/build/bin/lean4export}"
: "${COMPARATOR_NANODA:=$HOME/tools/nanoda_lib/target/release/nanoda_bin}"
: "${COMPARATOR_LOGS:=.lake/comparator-logs}"
export COMPARATOR_LANDRUN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA
for t in "$COMPARATOR_BIN" "$COMPARATOR_LANDRUN" "$COMPARATOR_LEAN4EXPORT" "$COMPARATOR_NANODA"; do
  [ -x "$t" ] || { echo "missing executable: $t"; exit 2; }
done
mkdir -p "$COMPARATOR_LOGS"
log="$COMPARATOR_LOGS/AlternatingSpinnersAudit.log"; t0=$(date +%s)
lake env "$COMPARATOR_BIN" AlternatingSpinnersAudit/comparator.json < /dev/null > "$log" 2>&1; rc=$?
dt=$(( $(date +%s) - t0 ))
if [ $rc = 0 ] && grep -Fxq 'Your solution is okay!' "$log" && grep -q 'nanoda kernel accepts the solution' "$log"; then
  echo "AlternatingSpinnersAudit: OK (${dt} s)"
else
  echo "AlternatingSpinnersAudit: FAILED rc=$rc (${dt} s), log $log"; tail -5 "$log"; exit 1
fi
