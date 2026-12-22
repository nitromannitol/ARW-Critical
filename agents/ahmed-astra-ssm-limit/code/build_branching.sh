set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/branching.tex > work/branching-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/branching.tex > work/branching-build.log
pdftotext -layout work/branching.pdf work/branching.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/branching-build.log || true
