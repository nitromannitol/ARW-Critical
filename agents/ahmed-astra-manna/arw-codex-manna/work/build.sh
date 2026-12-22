#!/bin/bash
set -eu
for n in 1 2 3
do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=work results/feedback.tex > work/tex-build.txt
done
cp work/feedback.pdf results/feedback.pdf
pdftotext -layout results/feedback.pdf work/pdf.txt
grep -iE 'Warning|Overfull|Underfull|Output written' work/tex-build.txt || true
