# Roadmap: from a learned key to a key resting on a standard assumption

This plan came out of a two-round review from three angles: first principles, the literature, and intuition. The three converged on one plan. Each milestone below has a kill test, and a failure stops the line it belongs to.

## Consensus findings
- **Clone barrier.** Any classical law whose state can be read and rewritten at its working precision can be cloned. So "no-cloning as a law" is dead, and security must come from complexity, not substrate.
- **Locality lemma.** If a port's dose depends only on that port's own state, the final state depends only on write counts, not order. A residue that carries order must read shared cell state, so it tags every port written by the same lesson, as partial doses do.
- **No reduction to LWR.** LWR (learning with rounding) needs a public matrix, outputs linear over Z_q and wrap-around arithmetic. Here the matrix is the secret P and the cap saturates.
- **"Swallow, never cut" adds no hardness.** The attacker only needs some consistent history, and swallowing gives them more freedom. It is still useful as the cut-free interface mechanism.
- **Interface model where every read writes.** This is essentially stateful tamper-proof hardware, where Goyal et al. (TCC'10) already obtain one-time memories and one-time programs. So it is a model result. The one new twist is Lamport keys made of lived packings.
- **Classification conjecture.** The claim is that guarded laws are one-way above c*(t, C), while unguarded laws stay polynomial; the BSF control supports the unguarded half. It must be stated against restricted algorithms (low-degree, SQ, SoS), not as a theorem implying P ≠ NP. It belongs to the planted-CSP / Goldreich family; prior art includes Applebaum, Feldman–Perkins–Vempala, Allen–O'Donnell–Witmer and Kothari–Mori–O'Donnell–Witmer.

## Milestones

**M0. Does the asset survive?**
- Tests:
  - opacity;
  - degree-≤6 low-degree statistics;
  - BP and SP that use the boundary lessons (lessons partly inside W);
  - hidden entropy of P given W at n ≤ 40;
  - a full solve at n = 360, c = 4.
- Kill if any distinguishing AUC grows toward 1 with n, or if n = 360 at c = 4 solves in under 10^6 conflicts. Either ends the main route.

**M1. Classification tests.**
- Tests:
  - the natural learner at t = 2, C = 2 under SAT scaling;
  - guards plus weak depression (q = 0.2);
  - the BSF control scaled up.
- Kill if t = 2 is polynomial, or if guards plus depression stay exponential (that would mean the guards are not the cause).

**M2. Theory.**
- Work:
  - Lean necessity lemma: each guard is needed, and unguarded laws are easy;
  - a second-moment plurality threshold above c*;
  - an overlap-gap analysis.
- Kill if the second moment fails, i.e. plurality is not proved.

**M3. Reduction to a standard assumption. Time-boxed.**
- Work: attempt a reduction from planted 1-in-k SAT, or from Goldreich's function, to the greedy-learner ensemble. Alternatives:
  - prove that OWF exist iff the natural learner ensemble is hard on average;
  - public-key encryption that uses disjointness of P non-linearly (linear schemes are dead).
- Kill: the time box expires with no reduction.

**M4. Residues as hardness, inside the interface model.**
- Tests:
  - order-invariance check;
  - information per port;
  - LLL at n ≤ 100.
- Gated on M1 (needs t > 1).

**M5. Device safety.**
- Test: in the timed simulator, measure cut rate and fractional-attribution AUC; the quantised interface must bring cuts to 0.

**M6 (optional). One-shot signature in the interface model.**
- Work: Lamport keys stored in the learning one-time memory, with lived-packing keys. Exhaustive interface search on a 2–4-bit token, then a Lean proof.

## Outcomes
- M0–M2 passing: a learning-native one-way relation, with authorship erasure proved and the dependence on kernel-R's guards shown.
- M3 passing in addition: the natural learned key rests on a recognised hardness assumption.
- Already done for the designed-curriculum key: `lean/GoldKey.lean` proves that breaking it is exactly inverting Goldreich's function.
