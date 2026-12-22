set -eu
source work/env.sh
for pass in 1 2; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=work results/transient.tex >work/transient-build.log
done
pdftotext -layout work/transient.pdf work/transient.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/transient-build.log || true
cp work/transient.pdf results/transient.pdf
