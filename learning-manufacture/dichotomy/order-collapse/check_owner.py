"""Check of lean/OwnerCheck.lean by simulation of the guarded learner (dose 1, threshold t, cap C).

Random small instances: n <= 6 ports, random nonempty lessons, t in 1..3, C in 1..3, histories of random
length with repeated lessons, and mixed lives where direct writes raise gains (capped at C). Checks:
  (a) run_writer_ports / mrun_writer_ports: every port of every written lesson is >= 1 at the end;
  (b) not_written_of_zero / mrun_not_written_of_zero: a lesson with a port at 0 at the end was never
      written;
  (c) tag_iff: with a tag port carried by one lesson T only, the tag is nonzero iff T was written.
"""
import random, sys

def passes(t, C, g, T):
    return sum(g[p] for p in T) < t and any(g[p] < C for p in T)

def write(C, g, T):
    g = list(g)
    for p in T: g[p] = min(C, g[p] + 1)
    return g

def mrun(t, C, n, life):
    g = [0] * n; writers = []
    for kind, x in life:
        if kind == "learn":
            if passes(t, C, g, x): g = write(C, g, x); writers.append(x)
        else:
            g = [min(C, g[p] + x[p]) for p in range(n)]
    return g, writers

def main(trials, seed):
    rng = random.Random(seed); bad = {"a": 0, "b": 0, "c": 0}; zero_cases = tag_cases = 0
    for i in range(trials):
        n = rng.randint(2, 6); t = rng.randint(1, 3); C = rng.randint(1, 3)
        lessons = [tuple(sorted(rng.sample(range(n), rng.randint(1, n)))) for _ in range(rng.randint(1, 5))]
        mixed = i % 2 == 1
        life = []
        for _ in range(rng.randint(0, 10)):
            if mixed and rng.random() < 0.25:
                life.append(("raise", [rng.choice([0, 0, 1]) for _ in range(n)]))
            else:
                life.append(("learn", rng.choice(lessons)))
        g, W = mrun(t, C, n, life)
        if any(g[p] < 1 for T in W for p in T): bad["a"] += 1
        for T in set(lessons):
            if any(g[p] == 0 for p in T):
                zero_cases += 1
                if T in W: bad["b"] += 1
        # tag: port n carried by lesson 0 only
        T0 = lessons[0] + (n,)
        life2 = [(k, (T0 if (k == "learn" and x == lessons[0]) else x) if k == "learn" else x + [0]) for k, x in life]
        g2, W2 = mrun(t, C, n + 1, life2)
        tag_cases += 1
        if (g2[n] != 0) != (T0 in W2): bad["c"] += 1
    print(f"trials {trials} (half with direct upward writes), zero-port cases {zero_cases}, tag cases {tag_cases}")
    print(f"violations: (a) writer ports >= 1: {bad['a']}; (b) zero port => not written: {bad['b']}; (c) tag iff written: {bad['c']}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20000, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
