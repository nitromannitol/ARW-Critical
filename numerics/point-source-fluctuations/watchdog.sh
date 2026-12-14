#!/bin/bash
# Pause the ARW GPU jobs when suna runs hot; resume when it cools.
paused=0
while true; do
  g=$(nvidia-smi --query-gpu=temperature.gpu --format=csv,noheader,nounits | sort -n | tail -1)
  c=$(( $(cat /sys/class/thermal/thermal_zone*/temp | sort -n | tail -1) / 1000 ))
  if [ $paused = 0 ] && { [ $g -ge 75 ] || [ $c -ge 85 ]; }; then pkill -STOP -f arw_ps_gpu; paused=1; echo "$(date +%F\ %T) paused gpu=$g cpu=$c" >> out/watchdog.log; fi
  if [ $paused = 1 ] && [ $g -le 65 ] && [ $c -le 75 ]; then pkill -CONT -f arw_ps_gpu; paused=0; echo "$(date +%F\ %T) resumed gpu=$g cpu=$c" >> out/watchdog.log; fi
  echo "$(date +%T) gpu=$g cpu=$c paused=$paused" > out/watchdog.now
  sleep 5
done
