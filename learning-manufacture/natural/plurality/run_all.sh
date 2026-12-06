#!/bin/bash
cd "$(dirname "$0")"
python3 plural.py 60 3,3.5,4,4.5,5 20 20000 10 10 30 1000 res_60.jsonl > log_60.txt 2>&1
python3 plural.py 120 3,3.5,4,4.5,5 20 10000 10 10 30 1000 res_120.jsonl > log_120.txt 2>&1
python3 plural.py 240 3,3.5,4,4.5,5 20 4000 20 20 30 1000 res_240.jsonl > log_240.txt 2>&1
python3 plural.py 300 3,3.5,4,4.5,5 10 4000 20 20 30 1000 res_300.jsonl > log_300.txt 2>&1
echo DONE > done.txt
