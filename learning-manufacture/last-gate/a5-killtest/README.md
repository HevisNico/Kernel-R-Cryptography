# Kill test of the selector-cube targets: 3-forcing predicates against A₅

Results and reading: `../../RESULTS.md`, section "Kill test of the selector-cube targets".

**The cube.** Every port is present except the right-hand-side selectors, and exactly one selector per
constraint is present. All states of the cube have the same weight. On the cube a state is lived iff its
CSP has a solution, and its lived pasts are its solutions. So a slice separator restricted to the cube
decides "planted b" against "random b".

**The two targets.**
- **3-forcing predicates.** These are the Boolean 5-ary predicates of `lean/Statement.lean` (`ThreeForcing`), on
  m = Δn random injective 5-scopes:
  - PA = `18fb3ab`, the least maximal single-input correlation;
  - PB = `18bf1bb`, the least degree-1 Walsh weight;
  - MAJ5 = `fee8e880`.

  The curriculum is the gadget of `lean/CspGadget.lean`, padded with one hub as in `LawHub` (cap 1, t = 2),
  with both constraint ports C(j, 0) and C(j, 1), so that the state chooses b (`ktarget.py`).
- **A₅.** The relations are xyz = b over A₅. They live on a random 3-uniform hypergraph with m = 1.5n, or on a
  random 3-uniform d-regular hypergraph (d = 4, 5). Everything in this folder is run at the CSP level, which
  equals lived-or-not on the cube. The A₅ gadget curriculum itself is built and kill-tested in `gadget/`, with its
  own scripts, logs and README. The attacks of the literature on the same instances (CHVW's rank attack, an
  AOW-style spectral test, the Z₃ control) are in `attacks/`.

**Requirements.** Python 3 with `numpy`, `scipy` and `python-sat`, and `gcc` for `forcing.c`. Run every script
from this folder; outputs go to `logs/`.

**Seeds.**
- `step0.py`, `control_k3.py`, `gf3_on_target.py`, `ppdef.py` and `lincons.py` reproduce their logs exactly
  (checked). So do `summarize.py` and `sum4.py`, from the logged data.
- `e3_engines.py`, `e4_scale.py` and `e5_cdcl_timeout.py` seed with `hash(tag)`. Python randomises that hash
  per process unless `PYTHONHASHSEED` is fixed, so a rerun draws fresh instances.
- The seed of the logged `control_a5b.py` run was not recorded.

| script | measures | command that produced the log |
|---|---|---|
| `ktarget.py`, `e3_engines_lib.py` | library: wirings, the gadget, CNFs, single-input vote, WalkSAT | — |
| `step0.py` | model check of the target: final states = unions of maximal packings (k = 3, every order); exact cover ⇔ b in the range (k = 5, PA); random orders never reach an unlived state | `python3 step0.py > logs/step0.log` |
| `forcing.c`, `predstats.py`, `predcorr.py` | census of 3-forcing 5-ary predicates: balance, resilience, degree, degree-1 Walsh weights | `gcc -O2 -o forcing forcing.c && OUT=logs/forcing5.bin ./forcing` (prints 97536; takes minutes), then `python3 predstats.py logs/forcing5.bin > logs/predstats.log` and `python3 predcorr.py logs/forcing5.bin > logs/predcorr.log` |
| `e1_binding.py` | E1: insensitive (a, i) pairs; number of pasts of planted states (= preimages of b); one-variable switches | `python3 e1_binding.py 18fb3ab > logs/e1.log`; `python3 e1_binding.py fee8e880 MAJ5 > logs/e1_MAJ5.log` |
| `e2_swaps.py` | E2: local coverage and livedness of planted, random and swap-neighbour states (PA) | `python3 e2_swaps.py > logs/e2.log` |
| `e3_engines.py` | E3: CDCL, vote + walk, exact-cover LP, GF(2) cover equations, unit propagation, treewidth upper bound, minimal unsatisfiable core; 10 instances per size | `python3 e3_engines.py 18fb3ab PA_D2 16,24,32,48,64,96,128 2 > logs/e3_PA_D2.log`; `python3 e3_engines.py 18fb3ab PA_D3 16,24,32,48,64,96 3 > logs/e3_PA_D3.log`; `python3 e3_engines.py fee8e880 MAJ5_D2 16,24,32,48,64,96 2 > logs/e3_MAJ5_D2.log` |
| `e4_scale.py` | E4: CDCL on random b and vote + walk on planted b, 6 instances per size | `python3 e4_scale.py <P> <tag> <sizes> <Δ> 6 <TL>` with (P, tag, sizes, Δ) = (18fb3ab, PA_D1.1, 128,256,512,1024, 1.1), (18fb3ab, PA_D1.25, same, 1.25), (18fb3ab, PA_D1.5, 64,128,256,512,1024, 1.5), (18fb3ab, PA_D2, 128,…,1024, 2), (18bf1bb, PB_D2, 128,…,1024, 2), (fee8e880, MAJ5_D1.25, 128,…,1024, 1.25); output to `logs/e4_<tag>.log`. TL is the CDCL time limit in seconds; its value was not recorded, and no logged run reached it (longest CDCL run 15.5 s). |
| `e5_cdcl_timeout.py` | E5: CDCL with a hard 300 s limit near the threshold, and vote + walk | `python3 e5_cdcl_timeout.py 18fb3ab PA_D1.25 1024,1536,2048 1.25 3 300 > logs/e5_PA_D1.25.log`; `python3 e5_cdcl_timeout.py 18fb3ab PA_D1.1 1024,1536 1.1 3 300 > logs/e5_PA_D1.1.log`. Both runs were stopped by hand: the logs hold 7 and 5 instances. |
| `summarize.py`, `sum4.py` | tables of E1–E3 and of E4 | `python3 summarize.py > logs/summary_e1e2e3.txt`; `python3 sum4.py > logs/summary_e4.txt` |
| `gf3_on_target.py` | GF(3) and GF(5) cover equations on the PA and MAJ5 targets | `python3 gf3_on_target.py > logs/gfq_on_target.log` |
| `gf3.py`, `control_k3.py` | control K₃: the GF(3) linear template with selectors; GF(3), GF(2) cover equations and LP on planted and random b | `python3 control_k3.py > logs/control_k3.log` |
| `control_a5.py` | library: A₅ tables, CNF encoding, min-conflicts local search. Its own run (n = 8–32) was lost and is not used. | — |
| `control_a5b.py` | A₅ on random 3-uniform hypergraphs, m = 1.5n: CDCL on random and planted b (240 s limit), min-conflicts with 2000n steps on planted b | `python3 control_a5b.py 40,48,56,64 big <seed> > logs/control_a5_big.log` |
| `control_a5_reg.py` | A₅ on random 3-uniform d-regular hypergraphs: CDCL on random and planted b, min-conflicts on planted b. The script stops itself after 1300 s, so d = 5, n = 48 has 3 instances. `summary_a5_reg.txt` tabulates the medians of the two jsonl files. | `python3 control_a5_reg.py 4 12,24,36 4 <TL> > logs/control_a5_reg_d4.log`; `python3 control_a5_reg.py 5 12,24,36,48 4 <TL> > logs/control_a5_reg_d5.log`. TL was not recorded and was never reached (longest run 225 s). |
| `groups.py`, `ppdef.py` | the pp-definitions over A₅ (multiplication by constants, centre, constants, inverse, multiplication graph), pairwise uniformity of R_b, A₅ perfect | `python3 ppdef.py > logs/ppdef.log` |
| `lincons.py` | linear consequences of R_b: one-hot encoding over GF(2), GF(3), GF(5); affine hull of the 6-bit encoding | `python3 lincons.py > logs/lincons.log` |
| `expansion.py`, `expansion2.py` | least number of variables changed by any switch of the whole curriculum (via the switch lemma), by SAT; `expansion.py` also generates regular hypergraphs | `python3 expansion.py > logs/expansion.log`; `python3 expansion2.py > logs/expansion2.log` |
| `switch.py` | the whole-curriculum switch lemma, exhaustively with S₃, with and without the constraint port c_j | `python3 switch.py > logs/switch.log` |
| `percolate.py` | guess-and-propagate: the greedy seed from which latin propagation fixes every variable | `python3 percolate.py > logs/percolate.log` |
| `twin.py` | the abelian twin: latin property, 2-uniformity, and least switch size over Z₃, Z₅, S₃, A₅ on random hypergraphs | `python3 twin.py > logs/twin.log` (stopped by hand; partial) |
