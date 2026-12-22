set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/sharpcontact.tex > work/sharpcontact-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/sharpcontact.tex > work/sharpcontact-build.log
pdftotext -layout work/sharpcontact.pdf work/sharpcontact.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/sharpcontact-build.log || true
