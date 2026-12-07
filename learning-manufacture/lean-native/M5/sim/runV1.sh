cd "$(dirname "$0")"
python3 val3.py '{"te":2.45}' S_V1.jsonl short > S_V1.out 2>&1
python3 val3.py '{"te":2.45}' L_V1b.jsonl long '["xa","maj","rnd7"]' > L_V1b.out 2>&1
