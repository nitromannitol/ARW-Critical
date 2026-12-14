#!/bin/bash
# usage: run_d2.sh q device ; d = 2, n = 2^k
qs=$1; dev=$2
for q in $qs; do
for kb in "10 256" "12 256" "14 256" "16 128" "18 64" "20 16"; do set -- $kb; k=$1; B=$2
  n=$((1<<k)); step=$(( B<16 ? B : 16 )); [ $k -ge 18 ] && step=4; [ $k -ge 20 ] && step=1
  for ((s=0; s<B; s+=step)); do ./arw_ps_gpu 2 $n $q $((k*100000+s)) $step 0.3 $dev >> out/d2_q$q.txt 2>> out/d2_q$q.err; done
done
echo done >> out/d2_q$q.err
done
