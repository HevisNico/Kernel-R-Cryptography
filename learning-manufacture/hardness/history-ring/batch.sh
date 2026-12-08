#!/bin/bash
# batch.sh tag n t seed_from seed_to Dmax maxsec  -> results/<tag>.jsonl  (natural-key far forgeries, c=3)
cd "$(dirname "$0")"; mkdir -p results inst
tag=$1; n=$2; t=$3; s0=$4; s1=$5; Dmax=$6; ms=$7
for s in $(seq $s0 $s1); do
  [ -f inst/${tag}_$s.txt ] || python3 gen.py forge $n 3 $t $s inst/${tag}_$s.txt
  grep -q "\"inst/${tag}_$s.txt\"" results/$tag.jsonl 2>/dev/null && continue
  python3 run1.py inst/${tag}_$s.txt $Dmax $ms 300 >> results/$tag.jsonl
done
