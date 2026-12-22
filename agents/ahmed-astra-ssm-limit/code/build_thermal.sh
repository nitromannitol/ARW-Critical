set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/thermal.tex > work/thermal-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/thermal.tex > work/thermal-build.log
pdftotext -layout work/thermal.pdf work/thermal.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/thermal-build.log || true
