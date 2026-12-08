#!/bin/bash
# one-hot history encoding of Goldreich xorAnd formulas, mo = 1.5 n outputs, y outside the image
cd "$(dirname "$0")"; mkdir -p results inst
for n in 8 10 12 14 16; do mo=$((3*n/2)); for s in 1 2 3; do f=inst/gold_${n}_$s.txt
  [ -f $f ] || python3 gen.py gold $n $mo $s $f
  grep -q "\"$f\"" results/gold.jsonl 2>/dev/null && continue
  python3 run1.py $f 3 900 30 >> results/gold.jsonl; done; done
