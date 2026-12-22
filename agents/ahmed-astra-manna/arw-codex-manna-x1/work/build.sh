set -eu
for i in 1 2 3
do
 pdflatex -output-directory=work -halt-on-error -interaction=nonstopmode results/retention.tex >work/build.txt
done
if grep -E 'Overfull|Underfull|Warning|undefined' work/retention.log
then exit 1
fi
cp work/retention.pdf results/retention.pdf
pdftotext -layout results/retention.pdf work/render.txt
pdfinfo results/retention.pdf | grep Pages
