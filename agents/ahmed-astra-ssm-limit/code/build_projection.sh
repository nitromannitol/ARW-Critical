set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/projection.tex > work/projection-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/projection.tex > work/projection-build.log
pdftotext -layout work/projection.pdf work/projection.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/projection-build.log || true
