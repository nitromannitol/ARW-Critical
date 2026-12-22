set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/contact8.tex > work/contact8-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/contact8.tex > work/contact8-build.log
pdftotext -layout work/contact8.pdf work/contact8.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/contact8-build.log || true
