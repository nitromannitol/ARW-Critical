set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/radius.tex > work/radius-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/radius.tex > work/radius-build.log
pdftotext -layout work/radius.pdf work/radius.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/radius-build.log || true
