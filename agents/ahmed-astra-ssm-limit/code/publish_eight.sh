set -eu
source work/env.sh
cp work/eight.tex results/eight.tex
for i in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=work results/eight.tex > work/eight-public.log
done
grep 'Output written' work/eight-public.log
if grep -E 'LaTeX Warning|Overfull|Underfull|undefined|duplicate ignored' work/eight-public.log; then exit 2; fi
pdftotext -layout work/eight.pdf work/eight.txt
if grep -F '??' work/eight.txt; then exit 2; fi
cp work/eight.pdf results/eight.pdf
