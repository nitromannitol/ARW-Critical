set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/sum.tex > work/sum-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/sum.tex > work/sum-build.log
pdftotext -layout work/sum.pdf work/sum.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/sum-build.log || true
