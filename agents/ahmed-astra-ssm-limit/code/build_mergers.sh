set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/mergers.tex > work/mergers-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/mergers.tex > work/mergers-build.log
pdftotext -layout work/mergers.pdf work/mergers.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/mergers-build.log || true
