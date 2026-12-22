set -eu
for pass in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=work results/comparison.tex >work/build.log
done
if grep -Ei 'warning:|Overfull|Underfull' work/comparison.log; then exit 1; fi
cp work/comparison.pdf results/comparison.pdf
pdfinfo results/comparison.pdf | grep Pages
pdftotext -layout results/comparison.pdf work/note.txt
