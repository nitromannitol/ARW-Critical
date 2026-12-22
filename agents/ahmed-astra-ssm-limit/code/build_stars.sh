set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/stars.tex > work/stars-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/stars.tex > work/stars-build.log
pdftotext -layout work/stars.pdf work/stars.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/stars-build.log || true
