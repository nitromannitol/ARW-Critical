set -eu
source work/env.sh
for pass in 1 2; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=work results/highd.tex >work/highd-build.log
done
pdftotext -layout work/highd.pdf work/highd.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/highd-build.log || true
cp work/highd.pdf results/highd.pdf
