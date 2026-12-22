#!/bin/bash
set -eu
for n in 1 2 3
do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=work results/property.tex > work/property-build.txt
done
cp work/property.pdf results/property.pdf
pdftotext -layout results/property.pdf work/property.txt
grep -iE 'Warning|Overfull|Underfull|Output written' work/property-build.txt || true
