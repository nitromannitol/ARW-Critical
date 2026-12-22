set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/periodthree.tex > work/periodthree-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/periodthree.tex > work/periodthree-build.log
pdftotext -layout work/periodthree.pdf work/periodthree.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/periodthree-build.log || true
