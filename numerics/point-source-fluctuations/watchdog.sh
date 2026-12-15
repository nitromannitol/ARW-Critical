#!/bin/bash
# Pause the ARW GPU jobs (processes named arw_ps_gpu*) when the machine runs hot; resume when it cools.
# Pause if any GPU reaches 75 C or the CPU 85 C. Resume when GPUs 0 and 2 (the ones these jobs use)
# are at most 65 C, GPU 1 at most 72 C, and the CPU at most 75 C.
paused=0
while true; do
  t=($(nvidia-smi --query-gpu=temperature.gpu --format=csv,noheader,nounits))
  g=$(printf "%s\n" "${t[@]}" | sort -n | tail -1); u=$(( t[0] > t[2] ? t[0] : t[2] ))
  c=$(( $(cat /sys/class/thermal/thermal_zone*/temp | sort -n | tail -1) / 1000 ))
  if [ $paused = 0 ] && { [ $g -ge 75 ] || [ $c -ge 85 ]; }; then pkill -STOP -f arw_ps_gpu; paused=1; echo "$(date +%F\ %T) paused gpus=${t[*]} cpu=$c" >> out/watchdog.log; fi
  if [ $paused = 1 ] && [ $u -le 65 ] && [ ${t[1]} -le 72 ] && [ $c -le 75 ]; then pkill -CONT -f arw_ps_gpu; paused=0; echo "$(date +%F\ %T) resumed gpus=${t[*]} cpu=$c" >> out/watchdog.log; fi
  echo "$(date +%T) gpus=${t[*]} cpu=$c paused=$paused" > out/watchdog.now
  sleep 5
done
