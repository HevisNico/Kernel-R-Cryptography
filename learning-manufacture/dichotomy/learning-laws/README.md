# Guarded learning laws on one cell: brute-force checks

Exact checks behind the classification of guarded learning laws (`lean/notes/LearningLawDichotomy.md`;
Lean: `lean/LawReduce.lean`, `LawCapped.lean`, `LawBands.lean`, `LawPreload.lean`, `LawGadget.lean`,
`LawHub.lean`). All instances are small and decided exactly; every YES answer of a reduction is
replayed: an order is rebuilt from the witness by reverse peeling and run through the simulator.

Run from this folder, e.g. `python3 check_core.py 1 60`. The first argument is the seed, the
second the number of trials. `check_algos.py` needs `networkx`.

| Script | What it checks | Log |
|---|---|---|
| `law.py` | the model: four guards, dose, cap; brute force over all orders (`finals_perm`), the order-free solver (`finals_dp`), backtracking search (`lived_search`) | |
| `common.py` | witness replay, brute-force exact cover | |
| `check_core.py` | C0: solver = brute force for every guard; C1: dose reductions, max guard = veto, `lived_iff` (`t ≤ C`), Lemma R (`C = 1`), unique final in the order-free cells | `check_core.log` |
| `check_algos.py` | A1: `t = 1`, `k ≤ 2` is perfect matching; A2: per-port guards with `k = 2` are an exact `f`-factor (Tutte gadget) | `check_algos.log` |
| `check_reductions.py` | R1: exact cover embedding for `C ≥ 2`, `k ≥ t` (and its failure at `C = 1`); R2: Hamiltonian path at `t = 2`; R3: bipartite Hamiltonian path with preload gadgets, `t = 3..5` | `check_reductions.log` |
| `gadget.py` | the peel rule for 2-port lessons, gadget stuck/release test, an explicit gadget family | |
| `check_lean_gadget.py` | G1: the gadgets of `LawGadget.lean` pass stuck/release for `t = 3..15`; G2: the reduction with them, `t = 3..6` | `check_lean_gadget.log` |
| `check_bands.py` | bands `j = k` (exact cover), `j = 2` (matching meeting every colour, from SAT), `j = 1` (one option per group, from SAT), and `3 ≤ j < k` (exact cover with free padding); band cover for every `t ≤ kC − 1` | `check_bands.log` |
| `chf3.py` | E1: at `k = 3, t = 2, C = 1`, lived = blocking check + CHF3; E2: Gallai test; E3: NO instances | `chf3.log` |
| `chf3_gallai.py` | G1 (Gallai-type identity), G2 (strong form), G3 (per-vertex shortcut), G4 (deficiency form) on three instance families | `chf3_gallai.log` |
| `chf3_search.py` | adversarial hill-climbing for a counterexample to G1 | `chf3_search_{1,2,3}.log` |
| `chf3_gadget.py` | exhaustive search for a triple gadget that would reduce CHF3 to spanning hypertrees; parity lemma | `chf3_gadget.log` |
| `capped.py` | capped `k = 2`, `(t, C) = (3, 2)`: the pseudoforest-witness conjecture (refuted) | `capped.log` |
| `capped_k34.py` | `K_{C+1,C}` with all targets `C` at `t = 2C − 1`: count-feasible, not lived | `capped_k34.log` |
| `capped_probe.py`, `capped_probe2.py` | how often a count-feasible target is not lived in capped cells (`capped_probe2.py`: seeded variant on denser instances) | `capped_probe.log` |

Summary of the logs: all required checks pass (`ALL PASS` / `ALL REQUIRED PASS`). The expected
failures are the R1 embedding at `C = 1` (163 of 756), the strong Gallai form G2 and the
per-vertex shortcut G3 (CHF3 is open), and the pseudoforest conjecture (5 of 1,589).
