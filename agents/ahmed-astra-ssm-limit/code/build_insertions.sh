set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/insertions.tex > work/insertions-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/insertions.tex > work/insertions-build.log
pdftotext -layout work/insertions.pdf work/insertions.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/insertions-build.log || true
