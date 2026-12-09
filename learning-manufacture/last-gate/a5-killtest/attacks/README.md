# Literature attacks on the A₅ target: CHVW's rank attack, an AOW-style spectral test, the Z₃ control

Results and reading: `../../../RESULTS.md`, section "Kill test of the selector-cube targets", block
"Measured, literature attacks". The instances are those of `../gadget/`: G = A₅, constraints
x_u x_v x_w = b_j on a random 3-uniform d-regular hypergraph (d = 4, 5), linear where stated (two
constraints share at most one vertex), planted b = φ(W, x\*) or uniform b. These are the instances of
the block-local PRG candidate of Barak, Brakerski, Komargodski and Kothari (BBKK), with the index
triples taken from a regular hypergraph.

**What is tested.**
- **Rank attack** (`rankattack.py`). The attack of Chen, Hhan, Vaikuntanathan and Wee (CHVW, TCC 2019,
  IACR ePrint 2019/1085) on a subclass of the BBKK candidate. Only CHVW's abstract was read. The index
  pattern used here is the collaborator's reconstruction from search excerpts, not CHVW's text: a
  *rectangle* is four constraints (u_i, s, w_k), i, k ∈ {1, 2}, with a shared middle variable s. For a
  planted b the 8 × 8 matrix [ρ(b_{ik})] (ρ the 4-dimensional standard representation of A₅, rank mod
  10007) factors through ρ(x_s) and has rank ≤ 4. This is the exact consequence
  b₁₁ b₂₁⁻¹ b₂₂ b₁₂⁻¹ = 1, and it refutes a random b. Two constraints of a rectangle share two vertices
  {u_i, s}, so a linear host has no rectangle at any m.
- **Spectral norm test** (`spectral_cert.py`). An AOW-style test (Allen, O'Donnell, Witmer, FOCS 2015)
  built from pairs of constraints that share their third vertex (the pivot). A is the block matrix
  indexed by the (u, v) pairs that occur, with blocks Σ_ℓ ρ(b_{uvℓ}) ρ(b_{u′v′ℓ})^†, and a random b is
  declared refuted when ‖A‖ falls below a threshold. `spectral.py` is the scalar-character version
  (blocks replaced by the character of ρ, normalised). Read the caveat below before using the threshold.
- **Orthogonal check** (`spectral_orth.py`, added when the folder was integrated). The same test at
  m = Θ(n) with an orthogonal basis of the standard representation and the threshold that
  Cauchy–Schwarz gives for it.
- **Z₃ control** (`z3control.py`). x_u + x_v + x_w = b_j over GF(3) on the same linear hosts, solved by
  Gaussian elimination.

**Caveat on the spectral threshold.** `spectral_cert.py` writes ρ in the integer basis e_i − e₅ of the
sum-zero subspace, where ρ(g) is not orthogonal (max |ρρᵀ − I| = 3), and refutes when
‖A‖ < m·d/n with d = 4. The Cauchy–Schwarz argument in its docstring needs an orthogonal ρ, and then
gives SAT ⇒ ‖A‖ ≥ m²/(n_piv·P), where n_piv is the number of pivot variables and P the number of (u, v)
pairs. With an orthogonal ρ the planted ‖A‖ on a linear host is the largest pivot degree (3–5 here),
below m·d/n (5.3–6.7). So m·d/n would reject planted b, and the test as implemented is not a proved
certificate. Planted b never fell below it in the logged runs, and nothing was refuted. With the
orthogonal ρ and the Cauchy–Schwarz threshold (`spectral_orth.log`), nothing is refuted either:
planted and random b give the same ‖A‖.

**Requirements.**
- Python 3 with `numpy` and `scipy` (`scipy.sparse.linalg.svds`).
- The scripts import `a5lib.py` from `../gadget/`. `e4core_lin.py` is `make_linear` of
  `../gadget/e4_core.py` with an iteration cap of 400,000 instead of 200,000; the random stream is the
  same until the cap.
- The reruns below used Python 3.13, numpy 2.5.3 and scipy 1.18.1.
- Run every script from this folder. The `.jsonl` logs are opened in append mode, so move the old log
  away before a rerun.

**Seeds.** Each script seeds one `random.Random` per invocation, so the instances depend on the list
of sizes and parameters as well as on the seed: `rankattack.py` 918, `spectral.py` 515,
`spectral_cert.py` 777 (its function `regime_theta`, and `spectral_orth.py`, 2024), `z3control.py` 303.
`svds` starts from a random vector, so norms agree with the logs to about 10⁻⁶, not bit for bit.

**Reproduction.** Every command in the table was rerun in a clean copy of this folder, and the records
were compared with the logs (times excepted).
- Identical: `z3control.jsonl` (byte for byte), `rankattack_std4_lin.jsonl`, `spectral_a5.jsonl`,
  `spectral_cert.jsonl`, the second run in `rankattack_std4.jsonl` (records 31–48), and records 1–3 and
  16–25 of `spectral_cert_nl.jsonl`.
- `rankattack_std4.jsonl`, first run (records 1–30). Identical except records 13–15 and 28–30, labelled
  c1.6. They have m = 0.6·n^{3/2} (278 and 788): they come from an earlier version of the script that
  read the regime string differently. The current script gives m = 1.6·n^{3/2} (743 and 2,103) for those
  labels. Both versions find 0 rectangles there.
- `spectral_cert_nl.jsonl`, records 4–15 (labelled c = 2, 3, 4, 6). They have m = 260 = n(n − 1)/6 for
  every label: an earlier version capped m there. Their hosts are not linear (P < m). The current script
  does not reproduce them; it gives m = c·n^{3/2}. Every record of this run reports 0 refutations.
- `spectral_cert_theta.log` and `spectral_orth.log` were produced when the folder was integrated. The
  collaborator's run of `regime_theta` printed to the terminal only; the rerun matches the numbers in
  the collaborator's notes (‖A‖ ≈ 14–24 against thresholds 5.3–6.7).

| script | measures | command that produced the log |
|---|---|---|
| `rankattack.py` | rectangles, rank of the 8 × 8 block matrix for planted and random b, exact 4-cycle check; 3 instances per cell | `python3 rankattack.py 60,120 reg4,c0.2,c0.4,c0.8,c1.6 3` then `python3 rankattack.py 40,60 c1.6,c3.2,c6.4 3` → `logs/rankattack_std4.jsonl` (see above for records 13–15, 28–30); `python3 rankattack.py 30,60,120,240 reg4,reg5 3 --linear` → `logs/rankattack_std4_lin.jsonl`. `reg4`, `reg5`: d-regular hosts (m = dn/3); `cX`: m = X·n^{3/2} uniform ordered triples, not linear |
| `spectral.py` | scalar-character spectral matrix, planted against random, on linear hosts with m = c·n^{3/2} | `python3 spectral.py a5 60 0.1,0.3,0.6 3` → `logs/spectral_a5.jsonl` |
| `spectral_cert.py` | the norm test of the caveat, on linear hosts (default) or uniform triples (`--nonlinear`) with m = c·n^{3/2} | `python3 spectral_cert.py 60 0.1,0.3,0.6 3` → `logs/spectral_cert.jsonl`; `python3 spectral_cert.py 40 1,2,3,4,6 3 --nonlinear` (records 1–15, see above) then `python3 spectral_cert.py 40 2,4,6,8,10 2 --nonlinear` (records 16–25) → `logs/spectral_cert_nl.jsonl`; `python3 -c "import spectral_cert; spectral_cert.regime_theta()" > logs/spectral_cert_theta.log` (linear d = 4, 5 regular hosts, n = 60–360, one instance each) |
| `spectral_orth.py` | the m = Θ(n) run of `regime_theta` (same instances) with an orthogonal ρ and the threshold m²/(n_piv·P) | `python3 spectral_orth.py > logs/spectral_orth.log` |
| `z3control.py` | GF(3) Gaussian elimination on planted and random b, linear d = 4 hosts, m = 4n/3; 5 instances per size | `python3 z3control.py 30,60,120,240,480 5` → `logs/z3control.jsonl` |
| `e4core_lin.py` | library: `make_linear` (degree-preserving swaps until no two constraints share two vertices) | — |

**Not kept.** The downloaded papers, the compiled `__pycache__`, and a copy of `a5lib.py` identical to
`../gadget/a5lib.py`. Apart from the import path (now `../gadget/` and this folder), the collaborator's
scripts are unchanged.
