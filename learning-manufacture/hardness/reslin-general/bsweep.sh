#!/bin/bash
cd "$(dirname "$0")"
for D in 1.5 2 3; do for n in 1000 2000 4000 8000; do timeout 1200 ./bndc 5 fee8e880 $n $D 1 10 3000 5 | head -1; done; done
for D in 1.5 2; do for n in 1000 2000 4000 8000; do timeout 1200 ./bndc 6 220ef2de774f52c0 $n $D 1 10 3000 5 | head -1; done; done
for n in 1000 8000; do ./bndc 5 $(python3 -c "print(hex(sum(((a&1)^(a>>1&1)^(a>>2&1)^((a>>3&1)&(a>>4&1)))<<a for a in range(32)))[2:])") $n 1.5 1 10 50 5 | head -1; done
