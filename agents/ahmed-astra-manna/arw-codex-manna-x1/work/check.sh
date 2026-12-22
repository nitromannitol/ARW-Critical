#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1
py=${PYTHON:-"$HOME/opt/anaconda3/bin/python3"}
cc -O3 inputs/solvers/stat.c -o work/stat
python3 -B work/certify.py >work/certify.txt
for test in test trace flow mixed advance marks hits verify center cut finite sparse window combined
do
  echo "$test"
  "$py" -Bu "work/$test.py" >"work/$test.txt"
done
bash work/build.sh
