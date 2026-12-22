set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/rare.tex > work/rare-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/rare.tex > work/rare-build.log
pdftotext -layout work/rare.pdf work/rare.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/rare-build.log || true
