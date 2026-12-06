#!/usr/bin/env bash
# usage: run.sh how d limit_seconds n1,n2,...  (2 seeds each)
how=$1; d=$2; lim=$3
for n in ${4//,/ }; do for seed in 1 2; do
  timeout $lim python3 one.py $d $n $seed $how || echo "$how d=$d n=$n seed=$seed TIMEOUT>${lim}s"
done; done
