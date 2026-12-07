#!/bin/bash
cd "$(dirname "$0")"
P5=018fb3ab:5
for n in 12 16 20 24; do timeout 900 python3 pcdrv.py refute $P5 1.5 $n 3 6; done
for n in 12 16 20 24; do timeout 900 python3 pcdrv.py refute maj5 1.5 $n 3 6; done
for n in 16 20 24; do timeout 900 python3 pcdrv.py planted $P5 1.5 $n 4 1; timeout 900 python3 pcdrv.py planted $P5 1.5 $n 5 1; done
for n in 30 40; do timeout 900 python3 pcdrv.py planted $P5 1.5 $n 4 1; done
