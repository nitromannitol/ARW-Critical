#!/bin/bash
# Run at the workspace root. The rational checks need only Python >= 3.8.
set -eu
export PYTHONDONTWRITEBYTECODE=1
exact_python="${EXACT_PYTHON:-/usr/bin/python3}"
solver_python="${SOLVER_PYTHON:-$HOME/opt/anaconda3/bin/python3}"
"$exact_python" -B work/certificate.py > work/certificate.txt
"$exact_python" -B work/series.py > work/series.txt
"$exact_python" -B work/revedge.py > work/revedge.txt
"$exact_python" -B work/sharp_exact.py > work/sharp_exact.txt
"$exact_python" -B work/partition_exact.py > work/partition_exact.txt
"$exact_python" -B work/phase.py > work/phase.txt
"$exact_python" -B work/expcoef.py > work/expcoef.txt
cc -O3 inputs/solvers/stat.c -o work/stat
for name in reproduce returns verify queue_check sizebias scale lists ports history delete hit sharp partition windows killlimit holes words boxes firstterms returnchains cutenvelope recordclip slots multires trim spatial pathmass parallel drift pathblocks
do
    outfile="$name"
    if [ "$name" = reproduce ]; then outfile=reproduced; fi
    "$solver_python" -B "work/$name.py" > "work/$outfile.txt"
    printf 'Finished %s\n' "$name"
done
cc -O3 work/bulk.c -lm -o work/bulk
work/bulk >work/bulk.txt
cc -O3 -Wall -Wextra work/meet.c -lm -o work/meet
work/meet >work/meet.txt
"$solver_python" -B work/walkcost.py >work/walkcost.txt
"$exact_python" -B work/pathcertificate.py >work/pathcertificate.txt
