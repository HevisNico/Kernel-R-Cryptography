#!/bin/bash
cd "$(dirname "$0")"
P6=220ef2de774f52c0:6
for n in 16 20 24 28; do timeout 900 python3 pcdrv.py planted maj5 1.5 $n 5 2; done
for n in 16 20 24 28; do timeout 900 python3 pcdrv.py planted $P6 1.5 $n 5 2; done
for n in 20 30 40 50 60; do timeout 600 python3 pcdrv.py planted xorand 1.5 $n 3 1; done
for n in 12 16 20 24; do timeout 900 python3 pcdrv.py refute $P6 1.5 $n 3 7; done
for n in 12 16 20 24; do timeout 900 python3 pcdrv.py refute xorand 1.5 $n 3 7; done
