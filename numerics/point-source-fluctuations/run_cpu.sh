#!/bin/bash
cd ~/arw-fluct
xargs -P 12 -L 1 sh -c "./arw_ps \$0 \$1 \$2 \$3 >> out/d\$0_q\$2.txt 2>> out/d\$0_q\$2.err" < jobs.txt
echo done > out/cpu.done
