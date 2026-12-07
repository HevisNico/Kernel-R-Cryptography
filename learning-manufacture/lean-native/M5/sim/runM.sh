cd "$(dirname "$0")"
python3 val3.py '{"te":2.45}' S_V1m.jsonl short > S_V1m.out 2>&1
python3 val4.py V4m.jsonl > V4m.out 2>&1
python3 val3.py '{"te":2.6}' L_te26.jsonl long '["and","or"]' > L_te26.out 2>&1
