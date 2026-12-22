set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/excess.tex > work/excess-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/excess.tex > work/excess-build.log
pdftotext -layout work/excess.pdf work/excess.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/excess-build.log || true
