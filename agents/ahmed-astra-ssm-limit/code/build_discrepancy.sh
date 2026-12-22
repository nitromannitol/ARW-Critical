set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/discrepancy.tex > work/discrepancy-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/discrepancy.tex > work/discrepancy-build.log
pdftotext -layout work/discrepancy.pdf work/discrepancy.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/discrepancy-build.log || true
