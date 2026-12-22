set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/palm.tex > work/palm-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/palm.tex > work/palm-build.log
pdftotext -layout work/palm.pdf work/palm.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/palm-build.log || true
