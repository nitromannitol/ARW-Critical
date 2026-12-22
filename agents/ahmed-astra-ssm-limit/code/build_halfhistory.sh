set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/halfhistory.tex > work/halfhistory-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/halfhistory.tex > work/halfhistory-build.log
pdftotext -layout work/halfhistory.pdf work/halfhistory.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/halfhistory-build.log || true
