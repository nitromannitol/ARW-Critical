set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/routing.tex > work/routing-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/routing.tex > work/routing-build.log
pdftotext -layout work/routing.pdf work/routing.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/routing-build.log || true
