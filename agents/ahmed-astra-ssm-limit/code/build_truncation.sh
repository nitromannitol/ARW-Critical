set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/truncation.tex > work/truncation-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/truncation.tex > work/truncation-build.log
pdftotext -layout work/truncation.pdf work/truncation.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/truncation-build.log || true
