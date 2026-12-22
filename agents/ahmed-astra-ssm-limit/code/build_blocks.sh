set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/blocks.tex > work/blocks-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/blocks.tex > work/blocks-build.log
pdftotext -layout work/blocks.pdf work/blocks.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/blocks-build.log || true
