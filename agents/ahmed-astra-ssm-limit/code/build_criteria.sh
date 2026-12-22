set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/criteria.tex > work/criteria-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/criteria.tex > work/criteria-build.log
pdftotext -layout work/criteria.pdf work/criteria.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/criteria-build.log || true
