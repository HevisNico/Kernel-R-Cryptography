for cfg in "6 2 1" "6 3 2" "6 4 3" "7 2 4" "7 3 5" "7 4 6" "8 2 7" "8 3 8" "8 4 9"; do
  set -- $cfg; timeout 1500 python3 compose.py $1 $2 $3 1 0
done
for cfg in "6 2 1" "6 3 2" "7 2 4" "7 3 5"; do
  set -- $cfg; timeout 1500 python3 compose.py $1 $2 $3 0 0
done
