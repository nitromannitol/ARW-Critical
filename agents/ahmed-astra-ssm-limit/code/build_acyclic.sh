set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/acyclic.tex > work/acyclic-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/acyclic.tex > work/acyclic-build.log
pdftotext -layout work/acyclic.pdf work/acyclic.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/acyclic-build.log || true
