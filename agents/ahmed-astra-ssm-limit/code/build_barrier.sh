set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/barrier.tex > work/barrier-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/barrier.tex > work/barrier-build.log
pdftotext -layout work/barrier.pdf work/barrier.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/barrier-build.log || true
