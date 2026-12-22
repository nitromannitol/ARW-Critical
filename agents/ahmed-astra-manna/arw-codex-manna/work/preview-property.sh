#!/bin/bash
set -eu
pdftoppm -scale-to 525 -png results/property.pdf work/pnote
montage work/pnote-*.png -tile 4x -geometry +4+4 -background '#ddd' work/pall.png
