set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/temporal.tex > work/temporal-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/temporal.tex > work/temporal-build.log
pdftotext -layout work/temporal.pdf work/temporal.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/temporal-build.log || true
