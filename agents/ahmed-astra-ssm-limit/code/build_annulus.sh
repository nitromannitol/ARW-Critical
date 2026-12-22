set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/annulus.tex > work/annulus-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/annulus.tex > work/annulus-build.log
pdftotext -layout work/annulus.pdf work/annulus.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/annulus-build.log || true
