set -eu
source work/env.sh
for pass in 1 2; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=work results/manna.tex >work/manna-build.log
done
pdftotext -layout work/manna.pdf work/manna.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/manna-build.log || true
cp work/manna.pdf results/manna.pdf
