set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/finiteprobes.tex > work/finiteprobes-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/finiteprobes.tex > work/finiteprobes-build.log
pdftotext -layout work/finiteprobes.pdf work/finiteprobes.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/finiteprobes-build.log || true
