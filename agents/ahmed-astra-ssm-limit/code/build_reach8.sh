set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/reach8.tex > work/reach8-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/reach8.tex > work/reach8-build.log
pdftotext -layout work/reach8.pdf work/reach8.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/reach8-build.log || true
