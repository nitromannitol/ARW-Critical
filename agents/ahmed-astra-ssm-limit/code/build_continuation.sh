set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/continuation.tex > work/continuation-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/continuation.tex > work/continuation-build.log
pdftotext -layout work/continuation.pdf work/continuation.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/continuation-build.log || true
