set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/smoothing.tex > work/smoothing-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/smoothing.tex > work/smoothing-build.log
pdftotext -layout work/smoothing.pdf work/smoothing.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/smoothing-build.log || true
