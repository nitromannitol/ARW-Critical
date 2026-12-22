set -eu
source work/env.sh
"$PYTHON" work/write_eight.py
for i in 1 2 3; do
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/eight.tex > work/eight-build.log
done
pdftotext -layout work/eight.pdf work/eight.txt
grep -E 'Warning|Overfull|Underfull|Output written|duplicate ignored' work/eight-build.log | tail -25 || true
