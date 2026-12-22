set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/list.tex > work/list-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/list.tex > work/list-build.log
pdftotext -layout work/list.pdf work/list.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/list-build.log || true
