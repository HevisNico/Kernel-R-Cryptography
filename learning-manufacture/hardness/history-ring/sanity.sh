#!/bin/bash
# sanity controls: sparse Count3 (p=3 must give D=1), PHP (D vs floor(n/2)+1, K*, nu), honest SAT (never refuted)
# usage: ./sanity.sh [quick]   (quick: one Count3 instance per size, PHP n <= 5, one honest instance)
cd "$(dirname "$0")"; mkdir -p results inst; out=results/sanity.jsonl
if [ "$1" = quick ]; then out=results/sanity_quick.jsonl; S="1"; PHP="3 4 5"; HON="1"; else S="1 2 3"; PHP="3 4 5 6 7 8"; HON="0 1 2"; fi
: > $out
for m in 31 47 61 91; do for s in $S; do python3 gen.py count3 $m 3 $s inst/c3_${m}_$s.txt; python3 run1.py inst/c3_${m}_$s.txt 4 300 60 >> $out; done; done
[ "$1" = quick ] || for m in 31 47; do python3 gen.py count3 $m 6 1 inst/c3d_${m}.txt; python3 run1.py inst/c3d_${m}.txt 4 300 60 >> $out; done
for n in $PHP; do python3 gen.py php $n inst/php$n.txt; python3 run1.py inst/php$n.txt 7 900 120 >> $out; done
for t in $HON; do python3 gen.py honest 30 4 $t inst/honest_$t.txt; python3 run1.py inst/honest_$t.txt 4 300 60 >> $out; done
