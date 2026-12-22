set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/tilted.tex > work/tilted-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/tilted.tex > work/tilted-build.log
pdftotext -layout work/tilted.pdf work/tilted.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/tilted-build.log || true
