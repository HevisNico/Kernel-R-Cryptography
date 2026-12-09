"""Re-run the count condition of selected undecided (QT) examples with a longer time limit.
Usage: longrun.py --data FILE --run RUN.jsonl --example E --tlim SECONDS"""
import argparse, json, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forgery_sms as F

ap = argparse.ArgumentParser()
ap.add_argument("--data", required=True); ap.add_argument("--run", required=True)
ap.add_argument("--example", type=int, required=True); ap.add_argument("--tlim", type=float, default=1200)
a = ap.parse_args()
h = json.loads(open(a.run).readline())["header"]
rows = F.load(a.data, h["dedupe"], h.get("format", "sms"))
if h.get("subsample"): rows = F.random.Random(1000 + h["seed"]).sample(rows, h["subsample"])
X, Y, vocab = F.featurise(rows, h["min_df"], h.get("max_features", 0)); n = len(X); nfeat = len(vocab)
rng = F.random.Random(h["seed"]); order = list(range(n)); rng.shuffle(order)
V, writers = F.train(X, Y, order, nfeat)
st, S, dt = F.solve_subset(V, X, Y, a.example, nfeat, a.tlim, writers)
print(json.dumps(dict(run=os.path.basename(a.run), example=a.example, status=st, seconds=round(dt, 1), tlim=a.tlim)))
