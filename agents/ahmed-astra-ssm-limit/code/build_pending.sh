set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/pending.tex > work/pending-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/pending.tex > work/pending-build.log
pdftotext -layout work/pending.pdf work/pending.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/pending-build.log || true
