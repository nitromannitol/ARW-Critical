set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/score.tex > work/score-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/score.tex > work/score-build.log
pdftotext -layout work/score.pdf work/score.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/score-build.log || true
