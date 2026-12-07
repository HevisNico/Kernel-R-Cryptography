cd "$(dirname "$0")"
python3 val3.py '{"te":2.45}' L_V1.jsonl long '["and","or"]' > L_V1.out 2>&1
python3 val3.py '{"te":2.45,"ubp":0.235}' L_V2.jsonl long '["and","or"]' > L_V2.out 2>&1
python3 val3.py '{"te":2.45,"ubp":0.235,"td":0.80}' L_V3.jsonl long '["and","or"]' > L_V3.out 2>&1
python3 val3.py '{"te":2.45,"ubp":0.235,"td":0.80,"sat":true}' L_V4.jsonl long '["and","or"]' > L_V4.out 2>&1
