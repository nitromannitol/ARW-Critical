set -eu
source work/env.sh
for pass in 1 2; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=work results/exterior.tex >work/exterior-build.log
done
pdftotext -layout work/exterior.pdf work/exterior.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/exterior-build.log || true
cp work/exterior.pdf results/exterior.pdf
