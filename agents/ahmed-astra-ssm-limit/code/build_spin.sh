set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/spin.tex > work/spin-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/spin.tex > work/spin-build.log
pdftotext -layout work/spin.pdf work/spin.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/spin-build.log || true
