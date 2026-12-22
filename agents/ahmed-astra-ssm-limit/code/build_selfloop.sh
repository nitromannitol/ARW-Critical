set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/selfloop.tex > work/selfloop-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/selfloop.tex > work/selfloop-build.log
pdftotext -layout work/selfloop.pdf work/selfloop.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/selfloop-build.log || true
