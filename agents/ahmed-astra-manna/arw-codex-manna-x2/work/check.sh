set -eu
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
PYSOLVER=${PYSOLVER:-"$HOME/opt/anaconda3/bin/python3"}
cc -O3 inputs/solvers/stat.c -o work/stat
for script in check forced more joint fixed strong letters separate tagged finite records; do
    "$PYSOLVER" -B "work/$script.py" > "work/$script.txt"
    echo "$script completed"
done
python3 -B work/certify.py >work/certify.txt
echo 'Rational checks completed'
bash work/build.sh
