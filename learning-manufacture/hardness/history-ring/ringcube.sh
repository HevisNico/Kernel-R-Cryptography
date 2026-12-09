#!/bin/bash
# Ring vs cube: the same forgery with conflicts as ring zeros (history ring) and as degree-2 axioms x_a*x_b
# in the plain Boolean cube. Prints D and H(k) = dim V_k / (C_{D-1} cap V_k), k <= D-1, over F2, for both.
# usage: ./ringcube.sh   -> results/ring_vs_cube.txt
cd "$(dirname "$0")"; mkdir -p results inst; out=results/ring_vs_cube.txt; : > $out
H() { awk '/^RESULT/{d=$3} /^PIVOTS_BY_SIZE/{n=NF-1; for(i=2;i<=NF;i++) p[i-2]=$i} /^FACES_BY_SIZE/{for(i=2;i<=NF;i++) f[i-2]=$i}
  END{s="H="; cp=0; cf=0; for(k=0;k<n;k++){cp+=p[k]; cf+=f[k]; s=s (k?",":"") (cf-cp)}; print d, s, "monomials of degree <= D-1:", cf}'; }
for spec in "m30 40 13 3" "m30 40 13 7" "m30 40 13 11" "m48 62 21 1" "m48 62 21 7"; do set -- $spec
  f=inst/$1_$4.txt; [ -f $f ] || python3 gen.py forge $2 3 $3 $4 $f; python3 gen.py cube $f inst/$1_$4_cube.txt
  echo "$1_$4 ring: $(./srpc3 2 3 < $f 2>/dev/null | H)" >> $out
  echo "$1_$4 cube: $(./srpc3 2 3 < inst/$1_$4_cube.txt 2>/dev/null | H)" >> $out
done
cat $out
