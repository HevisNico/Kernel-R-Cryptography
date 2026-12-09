# Do real update vectors behave like uniform SIS columns?

**Why.** `lean/ForgerySIS.lean` proves that a forgery of a run whose steps add fixed update vectors gives a short nonzero vector of the lattice L(A) = {z : A z ≡ 0 (mod q)}, where the columns of A are the update vectors in B-bit fixed point (q = 2^B). If A were uniform modulo q, finding such a vector would be as hard as standard lattice problems (Ajtai 1996 and successors). This folder tests that hypothesis on real updates.

**Kill test, fixed before the runs.** If lattices built from real updates are markedly easier to attack than lattices built from uniform matrices of the same shape, the hypothesis falls, and only the proved reduction is kept.

**Result: the hypothesis falls.** Real update vectors are far from uniform modulo q, and lattice reduction finds much shorter vectors in their lattices: in 214 of 216 instances, with a median ratio of 0.12 to the uniform case.

## Protocol (`gradient_sis.py`, `summary.py`)

**Sources.** Two real datasets bundled with scikit-learn (no download): Wisconsin breast cancer (569 examples, 30 features) and digits (1,797 images of 8×8 pixels, label "digit ≥ 5"). Features are standardised, with a bias input.
- `lin-*`: linear model, update u_i = y_i·x_i (perceptron or hinge update; the learning rate is absorbed in the fixed-point scale). This is the case the Lean reduction covers.
- `mlp-*`: a ReLU network with one hidden layer of 16 units, logistic loss, float SGD for 5 epochs; per-example gradients at that checkpoint. This is outside the reduction, since an example's update changes with the weights; it shows whether the picture holds for a network.

**Fixed point.** u = round(s·g) with one global scale per source, chosen so that the 99th percentile of |s·g| is 2^r. r = 6, 10, 14 bits of dynamic range; weights are 16-bit two's complement, q = 2^16.

**Lattice test.** For each source, r, and shape (N examples, k parameters) ∈ {(60, 8), (80, 10), (100, 16)}: 6 draws of N random examples and k random parameters. Three matrices of the same shape:
- **real**: the quantised updates;
- **uniform**: entries uniform modulo q (the hypothesis);
- **shuffled**: each row of the real matrix permuted across examples. The values of each parameter are kept, the dependence between parameters is removed.

L(A) is reduced with LLL, BKZ-10 and BKZ-20 (`../sms/latred.c`) through the embedding (e_i | W·a_i), (0 | W·q·e_j) with W = 128. The shortest nonzero vector found is kept, and every vector is checked exactly to satisfy A z ≡ 0 (mod q).

**Run.**
```sh
python3 gradient_sis.py uniformity --r 6,10,14 > runs/uniformity.md
python3 gradient_sis.py silent > runs/silent.md
python3 gradient_sis.py lattice --source lin-bc --r 6 --N 60 --k 8 --draws 6 --latred ./latred > runs/lin-bc-r6-N60-k8.jsonl
python3 summary.py > runs/summary.md
```
Needs Python 3 with numpy and scikit-learn, and `latred` compiled from `../sms/latred.c` (`cc -O2 -o latred latred.c -lm`).

## 1. Uniformity of the entries (`runs/uniformity.md`)

Total variation distance (TV) between the distribution of the quantised entries and the uniform one; "noise" is the TV of a uniform sample of the same size.

| source | r | TV mod q | TV mod 2^4, all entries | TV mod 2^4, entries with abs ≥ 2^6 | noise (all / abs ≥ 2^6) |
|---|---|---|---|---|---|
| lin-bc | 10 | 0.974 | 0.030 | 0.034 | 0.011 / 0.013 |
| lin-bc | 14 | 0.852 | 0.029 | 0.029 | 0.012 / 0.011 |
| lin-digits | 10 | 0.983 | 0.076 | 0.070 | 0.005 / 0.005 |
| lin-digits | 14 | 0.975 | 0.079 | 0.080 | 0.004 / 0.005 |
| mlp-bc | 10 | 0.975 | 0.690 | 0.016 | 0.003 / 0.012 |
| mlp-bc | 14 | 0.922 | 0.602 | 0.009 | 0.003 / 0.007 |
| mlp-digits | 10 | 0.980 | 0.815 | 0.010 | 0.001 / 0.007 |
| mlp-digits | 14 | 0.951 | 0.741 | 0.006 | 0.001 / 0.004 |

- **All bits: far from uniform.** Gradients are small next to the range of the weights, so the high bits only repeat the sign. TV modulo q is 0.85 to 0.997; it would be 0 for uniform columns.
- **Low bits: uniform only for large network gradients.**
  - For the linear models, the low bits deviate from uniform by 2.4 to 18 times the sampling noise. The features take few distinct values: pixel levels for digits, and measurements rounded in the source data for breast cancer.
  - For the network, most entries are 0: dead ReLUs, and examples already well classified. Among large entries, the low bits are close to uniform: about 1.3 times the noise.

**Silent examples** (`runs/silent.md`). At the network checkpoint, the whole update vector of many examples rounds to zero: 18 to 47 % of examples for breast cancer and 29 to 70 % for digits, depending on r. Such an example leaves no trace on the weights at that point of training. No linear-model example does, and no two linear-model examples share a full update vector.

## 2. Lattice reduction (`runs/summary.md`)

Median over 6 draws of the shortest vector found (l2 norm; best of LLL, BKZ-10, BKZ-20). GH is the Gaussian heuristic for a uniform matrix, √(N/2πe)·q^(k/N).

| source | r | N | k | uniform: GH / found | shuffled | real | real / uniform | real / shuffled |
|---|---|---|---|---|---|---|---|---|
| lin-bc | 6 | 80 | 10 | 8.7 / 11.53 | 4.74 | 4.00 | 0.35 | 0.87 |
| lin-bc | 10 | 80 | 10 | 8.7 / 11.53 | 7.28 | 6.67 | 0.57 | 0.92 |
| lin-bc | 14 | 80 | 10 | 8.7 / 11.53 | 10.84 | 10.19 | 0.87 | 0.95 |
| lin-bc | 10 | 100 | 16 | 14.3 / 23.71 | 13.43 | 11.74 | 0.50 | 0.88 |
| lin-digits | 10 | 80 | 10 | 8.7 / 11.53 | 4.00 | 2.45 | 0.21 | 0.61 |
| lin-digits | 10 | 100 | 16 | 14.3 / 23.71 | 7.35 | 4.24 | 0.18 | 0.58 |
| mlp-bc | 10 | 80 | 10 | 8.7 / 11.53 | 1.00 | 1.00 | 0.09 | 1.00 |
| mlp-digits | 10 | 100 | 16 | 14.3 / 23.71 | 1.00 | 1.00 | 0.04 | 1.00 |

All 36 configurations are in `runs/summary.md`.

- **Real against uniform.** The real lattice gave a shorter vector in 214 of 216 instances. The median ratio is 0.12; by group it ranges from 0.04 (network) to 0.99 (linear, r = 14). **The kill test fires.**
- **Where the gap comes from.**
  - **Magnitude, mainly.** The shuffled matrices, which keep the values but not their joint structure, are almost as easy: median ratio real/shuffled 0.97. Small entries make short kernel vectors common, as if q were about 2^r instead of 2^16. The gap closes as r approaches the word size (lin-bc, r = 14: ratio 0.85 to 0.99).
  - **Structure, as well.** Real was shorter than shuffled in 117 instances, equal in 96 and longer in 3. On digits, columns repeat on the sampled parameters, which gives vectors of norm √2.
  - **Zeros, for the network.** An example whose update is zero on the sampled parameters gives a vector of norm 1.

## What this changes

- **Proved, unchanged.** Every forgery gives a short vector of L(A) (`ForgerySIS.lean`), and exact forgery is NP-complete in the worst case.
- **Dropped.** The argument that forging real training runs is as hard as lattice problems. Real update vectors are not uniform modulo q, and their lattices are measurably easier.
- **Not shown.** That forging is easy. A short vector of L(A) is a forgery only if it splits into two admissible update-count vectors: non-negative counts, consistent with the update rule, with *e* absent from the forged run. The easy direction of the reduction is the one that would be needed, and it is not proved. The measured hard band of `../sms/` is a separate, direct test of forgery and is unaffected.
- **A direct observation.** Under fixed point, a network example whose update rounds to zero leaves no trace when it is presented. This is deniability by rounding; it was measured at one checkpoint, not over a whole run.

## Limits

- Two small datasets, one network, one checkpoint; 6 draws per configuration.
- Random subsets of k parameters, not the full parameter vector. This makes all three lattices easier, in the same way.
- One global fixed-point scale per source, set by a percentile; a real accelerator fixes the scale differently.
- Attacks up to BKZ-20 without pruning. The three lattices are compared under the same attack; their true shortest vectors were not computed.
