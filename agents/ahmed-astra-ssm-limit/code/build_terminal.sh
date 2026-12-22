set -eu
source work/env.sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/terminal.tex > work/terminal-build.log
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=work work/terminal.tex > work/terminal-build.log
pdftotext -layout work/terminal.pdf work/terminal.txt
grep -E 'Warning|Overfull|Underfull|Output written' work/terminal-build.log || true
