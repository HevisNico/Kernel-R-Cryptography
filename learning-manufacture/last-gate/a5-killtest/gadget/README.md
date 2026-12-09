# The A₅ gadget, built: step 0 and the kill test at the gadget level

Results and reading: `../../../RESULTS.md`, section "Kill test of the selector-cube targets", block
"Measured, A₅ gadget". The CSP-level runs of the same test are one folder up (`../README.md`).

**The group and the hypergraph.**
- G = A₅, the 60 even permutations of 5 points, with (ab)(i) = a(b(i)).
- H is a random 3-uniform d-regular hypergraph: configuration model, simple edges, m = dn/3, wiring
  W(j) = (u, v, w).
- "Linear" means that two constraints share at most one vertex. It is obtained by degree-preserving swaps
  (`make_linear` in `e4_core.py`).
- The law is `LawHub`: cap 1, one hub, t = 2.

**The gadget.** This is the encoding with the constraint port c_j.
- **Ports.** The hub, c_j, the selectors σ_{j,b} (b ∈ G), and the cells e_{v,j,h} (one per incidence (v, j) and
  h ∈ G).
- **Lessons.** Every lesson contains the hub.
  - Var(v, g) = {e_{v,j,h} : j ∋ v, h ≠ g}. That is 59d ports besides the hub.
  - Con(j, a) = {c_j, σ_{j,a₁a₂a₃}} ∪ {e_{u,j,a₁}, e_{v,j,a₂}, e_{w,j,a₃}} for a ∈ G³. That is 5 ports besides the
    hub.
- **The input cube D.** It holds the hub, every c_j, every cell and one selector σ_{j,b_j} per constraint. It is
  one slice, of weight 1 + 182m.
- **Compression.** On D, a lesson Con(j, a) with a₁a₂a₃ ≠ b_j contains σ_{j,a₁a₂a₃} ∉ D, so it does not fit in the
  state. Only the 3,600 lessons with a₁a₂a₃ = b_j do.
  - The state therefore holds 60n + 3,600m lessons and 182m + 1 ports.
  - The scripts build this restricted curriculum (`Gadget(n, W, restrict_b=b)` in `a5lib.py`).
  - `step0.py` also checks a sample of 2,000 Con lessons outside it.
- **Lived on D.** A state is lived ⇔ s_b minus the hub has an exact cover ⇔ the system {x_u x_v x_w = b_j} is
  solvable. Pasts correspond to solutions by x ↦ {Var(v, x_v)} ∪ {Con(j, x|_j)}.

**Requirements.**
- Python 3 with `numpy`, `scipy` (`linprog` and `milp` with HiGHS, so scipy ≥ 1.9) and `python-sat` (Glucose4,
  Cadical153, `CardEnc`).
- The reruns below used numpy 2.5.3, scipy 1.18.1 and python-sat 1.9.dev26.
- Run every script from this folder. Outputs go to `logs/`.

**Logs that append.**
- `e1_rigid.py`, `e2_local.py`, `e4_core.py`, `e4b_excess.py` and `e5_cdcl.py` append to their log, so move the
  old log away before a rerun.
- `step0.py`, `step0b.py`, `e3_gadget.py`, `e6_pairs.py` and `e7_seed.py` overwrite theirs.

**Seeds and commands.**
- Every script seeds a fixed `random.Random` (`e2_local.py` also seeds NumPy). The seeds are in the table.
- One generator serves a whole invocation, so the instances depend on the list of sizes as well as on the seed.
- The commands below are reconstructed from the records (sizes, instances per size, arguments). The collaborator's
  notes do not list the command lines.
- Rerun here, with identical records except for the times:
  - `step0b.py`, `e3_gadget.py` and `e1_rigid.py 4 12,18 3`, in full;
  - `e2_local.py ab`, `e7_seed.py`, `e6_pairs.py 250 3`, `e4_core.py 4 24 3 linear` and `e4b_excess.py 4 24 2`;
  - the first record of `e1_rigid.py` (4 9 1, 4 12 1, 5 12 1, 4 24 1 100000 1) and of `e4_core.py` /
    `e4b_excess.py` at d = 5. The budget 100000 of the n = 24, 30 run is inferred: with the default 200000 the
    same record has one budget-stopped deletion call instead of two;
  - the first record of `e5_cdcl.py` (csp 4 12 1 240, csp 5 12 1 240, gadget 4 6 1 600), and `csp 4 6,9 2 240`
    in full, with the same conflict counts.

**Not kept.**
- Standard-output copies that repeat a log line for line: the `*.out` files of e1, e2, e3, e4, e4b, e5, step0
  and step0b.
- A process-id file.
- One line of `e2_local.py` pointed to a scratch copy of `../control_a5.py`. Its result was never used, so it was
  removed. Apart from that, the scripts differ from the originals only in their output paths.

| script | measures | command that produced the log |
|---|---|---|
| `a5lib.py` | library: A₅ tables, `solve3`, random d-regular hypergraphs, φ, the gadget and its D-state, the literal learner, Algorithm X, the one-hot CSP CNF | — |
| `step0.py` | step 0, run 1 (seed 15): the bijection between exact covers (Algorithm X) and solutions (backtracking), the literal learner along each cover, 100 random orders per state. Instances K4, n = 6, 9 (d = 3) and n = 12 (d = 4), with 3 planted and 3 random states each | `python3 step0.py` → `logs/step0_run1.log`. Stopped by hand after 10 states (K4 ×6, n = 6 ×4), before its `TOTAL` line, so the log holds only the bijection column. |
| `step0b.py` | step 0, run 2 (seed 15): the same checks on K4 and on n = 6, d = 3, with 2 planted and 2 random states each and 30 random orders per state | `python3 step0b.py` → `logs/step0_run2.log` (about 17 min) |
| `e1_rigid.py` | E1 (seed 1000 + d): uniqueness of the planted past (Glucose4 with the clause x ≠ x\*), and deletion-minimal certificates of presence, Var-absence and Con-absence. Each certificate is logged as (size, number of deletion calls stopped by the budget). The script stops itself after 1500 s. Arguments: d, sizes, instances per size, conflict budget (default 200000), certificate draws per instance (default 2) | `python3 e1_rigid.py 4 9 1`; `python3 e1_rigid.py 4 12,18 3`; `python3 e1_rigid.py 4 24,30 2 100000 1` (stopped by hand during n = 30, trial 1); `python3 e1_rigid.py 5 12,18 3` |
| `e2_local.py` | E2 (seed 77): (a) b_j uniform given x_v, and R_b pairwise uniform; (b) radius-1 tree balls, and pairs of constraints sharing two variables, on random d-regular H; (c) BP from random messages, its overlap with x\*, and BP-guided decimation; (d) min-conflicts with 10% random steps and 20000n steps | `python3 e2_local.py ab`; `python3 e2_local.py cd` (stopped by hand in part (d), at d = 5, n = 18) |
| `e3_gadget.py` | E3 (seed 33), on the compressed gadget: port multiplicities inside the state; unit propagation on the exact-cover CNF; the exact-cover LP (HiGHS) on planted b and on random b proved unsatisfiable by CaDiCaL; rank of the marginal map R_b → G³-marginals over GF(2), GF(3), GF(5) and Q; rank of the full cover system on unsatisfiable K4 instances | `python3 e3_gadget.py` (about 15 min) |
| `e4_core.py` | E4 (seed 4000 + d): the least peeling core, a rigorous lower bound on every certificate, by SAT with a cardinality constraint, on linear H. Each entry is (lower bound, upper bound); `null` means the SAT budget ran out at that lower bound | `python3 e4_core.py 4 24,48,96,144 3 linear`; `python3 e4_core.py 5 24,48,96,144 3 linear`. Both were stopped during n = 144, trial 1. |
| `e4b_excess.py` | E4b (seed 4500 + d): the least "excess core", a heuristic counting bound, by MILP (HiGHS, 120 s per call), on linear H. Each entry is (value found, proved optimal, dual bound) | `python3 e4b_excess.py 4 24,48,96 2`; `python3 e4b_excess.py 5 24,48,72 2` (stopped during n = 72, trial 1) |
| `e5_cdcl.py` | E5 (seed 500 + d, plus 7 in gadget mode): CaDiCaL conflicts on planted and random b, on the one-hot CSP (`csp`) or on the exact-cover CNF of the D-state (`gadget`). The solver runs in a child process killed after TL seconds. The script stops after a budget (default 1500 s). Arguments: mode, d, sizes, instances per size, TL | `python3 e5_cdcl.py csp 4 12,18,24,30,36 3 240`, then `python3 e5_cdcl.py csp 4 6,9 2 240` (appended, for comparison with the gadget); `python3 e5_cdcl.py csp 5 12,18,24,30,36,42,48 3 240`; `python3 e5_cdcl.py gadget 4 6,9,12 2 <TL>` (TL not recorded and never reached: the longest run took 195 s) |
| `e6_pairs.py` | E6 (seed 6): the pair-collision attack (union-find on pair products; every cycle gives a conjugacy constraint), on d = 4 regular H and on uniform H with m = c·n^{3/2}, c ∈ {0.1, 0.4, 0.8, 1.6, 3.2} | `python3 e6_pairs.py 250,500,1000,2000 3 > logs/e6_pairs.out` |
| `e7_seed.py` | E7 (seed 7): the guess-and-propagate seed, greedy among K candidates and in random order, on linear H, d = 4, 5 | `python3 e7_seed.py 250,500,1000,2000 2 30 > logs/e7_seed.out` |
