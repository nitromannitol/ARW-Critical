set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/shifts.tex > work/shifts-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/shifts.tex > work/shifts-build.log
pdftotext -layout work/shifts.pdf work/shifts.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/shifts-build.log || true
