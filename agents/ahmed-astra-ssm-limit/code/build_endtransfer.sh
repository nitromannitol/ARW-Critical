set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/endtransfer.tex > work/endtransfer-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/endtransfer.tex > work/endtransfer-build.log
pdftotext -layout work/endtransfer.pdf work/endtransfer.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/endtransfer-build.log || true
