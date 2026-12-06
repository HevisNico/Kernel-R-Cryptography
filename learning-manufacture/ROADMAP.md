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

---

# Second route: the lived commitment (review rounds 3–4)

The first route has been written up in `PAPER.md`. A second two-round review from the same three angles converged on a new target.

## Target
- **Committing.** Commit by living: run the guarded learner on a public, unplanted random curriculum and publish the state W. The curriculum must come from the receiver or a common random string, otherwise the committer can plant a switch.
- **Opening.** Open by revealing the lived packing P.
- **Collision.** A collision is two lives with the same W, i.e. a *switch*: two disjoint families that are exact covers of the same port set. Over the integers this is a {−1, 0, 1} vector in the kernel of the incidence matrix, with one + and one − at each touched port.
- **Binding** needs switches to be hard to find on a random curriculum, which is collision resistance of a compressing relation.
- **Hiding** needs plurality in min-entropy form: H∞(P | W) ≥ αn under the greedy order distribution.

**Classical position.** This is a Halevi–Micali-type commitment, statistically hiding and computationally binding, with the learning law as the hash. Statistical hiding is not known from one-way functions alone without many rounds (Haitner et al.).

**What the review settled.**
- **Switch size.** A union-bound first moment gives a smallest switch of about 0.0195·n ports at c = 4 and 0.0085·n at c = 6. So collisions are linear-size and short alternating cycles are not an attack.
- **A GF(2) collision is easy,** so all hardness rests on the integer, exactly-two-per-port constraints. Nearest relatives: SIS-type and FSB-type hashes (with Wagner and linearization attacks), and low-complexity CRH (Applebaum–Haramaty–Ishai–Kushilevitz–Vaikuntanathan).
- **Dead idea: resilient Goldreich predicates from random guarded networks.** A guarded cell is a positive threshold gate, hence unate, so depth-1 readouts are never 1-resilient. Random depth-2 networks gave at most 0.07% 1-resilient readouts at k = 5 and 7, and 0 of 2,400 at k = 9. The test with gains learned by the real rule is still open.
- **"Binding by isolation" is wrong:** binding needs collision resistance, not distance.

## Milestones (each with a kill test)

**B1. Binding.**
- Attacks: CDCL scaling to n = 300; dedicated small-switch growth and dense-core search; GF(2) even covers plus repair; lattice reduction on the integer kernel; Wagner-style merging; the LP relaxation on the 2-core. Scan c ∈ [3, 8] and report the best c.
- Kill if any attack is polynomial, or the cost drops below about 0.03 bits per port.

**B2. Hiding and deniability.** Using one enumerator at n = 60–120, measure:
- H∞(P | W) per port;
- per-lesson marginals and the backbone fraction (lessons present in every cover);
- the bias of a public parity of P given W.

Kill if H∞/n → 0 or the backbone fraction → 1.

**B3. Lean.**
- Collision ⇔ switch.
- Soundness of opening.
- The first-moment bound on switch size.
- The commitment theorem, conditional on binding and hiding.

Only if B1 and B2 pass.

**B4. Real rule.** Transfer to an error-gated, potentiate-only, binary-weight perceptron, as proof-of-learning or proof-of-unlearning that resists the "other history reaches the same weights" spoofing attack. Kill if forging is polynomial for the real rule.

**B5. Theory.**
- A min-entropy plurality proof, which closes the second-moment gap.
- A reduction of binding to a recognised problem (sparse SIS, regular syndrome decoding).

**Side tests.**
- Trapdoor variant: planted-switch keys indistinguishable from random ones.
- Fuzzy key: tolerance to partial memory (prior art: fuzzy extractors).

## Outcomes
- **B1–B4 passing:** a statistically hiding, computationally binding commitment produced by a learning law from an unplanted assumption, usable on a real mistake-driven rule.
- **Adding B5:** hiding proved unconditionally, against unbounded and quantum adversaries, or binding tied to a recognised problem.

---

# Toward a key, if B1 passes cleanly (review rounds 6–9)

A fresh three-angle review (first principles, literature, intuition) converged on one ranked plan. The rule for every new object was to invent it from our own material first and connect it to the literature only afterwards.

## Side findings
- **Recall threshold.** A holder who forgets a fraction ρ < ρ\* of the lived lessons gets them back exactly, in linear time, from W alone, by peeling. Measured ρ\*_peel ≈ 0.68 / 0.63 / 0.60 at c = 4 / 4.5 / 5, sharpening from n = 300 to 3,000. Knowing more than about 37 % of a life therefore exposes all of it. A solver-based measurement (n = 300, c = 4.5) agrees, up to a grey zone between the peeling and solver thresholds.
- **Lemma F (sketch).** A quantum check on the coherent life beats a single classical cover only through Fourier coefficients at switch vectors. Switches are linear-size, so low-degree checks gain nothing. Numerically, cover differences already span the whole GF(2) kernel with only 10²–10³ covers.
- **Consequence for the quantum branch.** The switch relation is probably *collapsing*. That gives collapse-binding (post-quantum) commitments, while quantum lightning from learning is unlikely (about 1 %).
- **Framing for B1.** "B1 passes cleanly" must be judged as cost against the smallest switch size, at 32–64-port switches. At n = 300 only 3–6-port switches are seen.

## Ranked candidates
1. **Lossy curriculum public-key encryption.** B2 already gives the lossy mode: on a random curriculum, W statistically hides P. What is missing is a *trapdoor curriculum* L\* that is indistinguishable from random and under which a lived W can be decoded.
   - **Scheme:** public key L\*, secret key τ. To encrypt, live a random order and send (W, seed, m ⊕ Ext(P)).
   - **Trapdoor families to try:**
     - *anchors:* a hidden disjoint packing; decryption guesses the lived anchors, then peels past the recall threshold;
     - a low-density peelable layer;
     - decoys forced out by a processing order hidden in τ.
   - **Template:** lossy trapdoor functions and lossy encryption (Peikert–Waters; Bellare–Hofheinz–Yilek). Every known instance is algebraic. A non-algebraic instance would also give dual-mode commitments and oblivious transfer.
   - **Known barrier:** hidden sparse structure (Applebaum–Barak–Wigderson, Alekhnovich, sparse LPN) tends to give only 2^Õ(√n) security.
2. **Quantum one-shot life key.** The public key is W and the secret key is the coherent life (a superposition of every cover of W). It is gated by two checks: a window test (a density where binding is at least 0.03 bits/port and two measurements return the same cover with probability κ ≤ 1/2, decreasing in n) and a statevector check of Lemma F at n ≤ 24.
3. **Floor:** a collapse-binding, statistically hiding commitment and an identification key.

## First experiment for rank 1: the trapdoor census
- **Setup:** c = 4.5–5, three trapdoor families, n = 300 / 600 / 1,200 (3,000 for anchors), at least 20 keys per point.
- **(a) Decryption.** Exact recovery of P in at least 99.9 % of ciphertexts, in polynomial (ideally near-linear) time.
- **(b) Invisibility.** Every distinguisher has AUC ≤ 0.55, flat in n. The distinguishers are: degree profile, small subgraphs, BP, low-degree features, and a *self-sampling* attacker who lives on the public curriculum. Kill if any AUC exceeds 0.6 and grows with n.
- **(c) Lossiness.** On random curricula the extractor yields at least 32 bits at statistical distance ≤ 2⁻¹⁶.
- **Kill:** no family passes both (a) and (b). If the best attack fits 2^Õ(√n), the scheme is in the ABW class: major, not the target.
- **Next, if a family survives:**
  1. scale to n = 1,000+ under the full attack suite;
  2. a Lean proof of decryption correctness and of the conditional security theorem;
  3. the plurality proof (second moment);
  4. chosen-ciphertext security via B1.

## Honest odds
- **The review's estimates:** a revolutionary key 2–3 % (mostly through the lossy encryption, about 1 % through the quantum key), and major+ about 30 %.

---

# Third route: a dichotomy theorem of memory (review round 10)

After B1 failed, the review was asked for the most important claim our ingredients support, in any field. All three angles, working independently, converged on the same object. It is not a key; it is a **classification of learning rules by the status of their own past**.

## The claim
- **Rule-to-constraint map.** Every learning rule R is mapped to the constraint its writes leave at a single port, its *history language* Γ_R. Examples: "exactly one writer", "at least one writer", a pairing, or nothing.
- **Order collapse.** The inverse problem of learning is exactly the CSP over Γ_R. The key lemma is that every solution is reachable by some lived order; this is proved for guarded t = 1 in `Plurality.lean`.
- **Dichotomy.** Recovering a past is polynomial iff Γ_R has a weak near-unanimity polymorphism, and NP-hard otherwise. This is the setting of Schaefer, Feder–Vardi and Bulatov–Zhuk.
- **Why kernel-R lands on the hard side.** Each ingredient removes one tractable case:
  - without the silence guard, the past is a trivial union;
  - free erasures add lattice operations;
  - partial doses make the problem LP-solvable.

  Silence guard + forward-only writes + whole doses leave "exactly one of k ≥ 3", which has no such polymorphism. GoldKey lifts that to OWF-hardness.
- **Random-curriculum layer.**
  - Below c₁ ≈ 3.65 the past is sealed (unique but hard).
  - Above c₁ it is erased (many pasts fit).
  - Once more than about 35–40 % of a life is known or signed, all of it is exposed (the recall threshold).
- **Corollary.** A store obeying the three rules cannot recall "when / from whom" unless it keeps a separate source index of at least H∞(P | W) = Θ(n) bits.
  - **Neuroscience:** source amnesia and the need for a hippocampus-like index would follow from error-gated, potentiation-only, all-or-none plasticity.
  - **Machine learning:** data attribution and verifiable unlearning would be feasible exactly for rules whose history language has a polymorphism.

**Neighbours.** CSP dichotomies; hippocampal indexing and complementary learning systems; all-or-none LTP; palimpsest memories (Fusi); training-data reconstruction (the readable side). What appears new is the rule-to-constraint map, the order-collapse lemma, and the three-ingredient characterisation.

**Risks.**
- The dichotomies are worst-case, so average-case behaviour needs the random-curriculum layer.
- Order collapse may fail beyond t = 1.
- Depression or analog doses may fall outside the class.
- A merely finite list of rules would be trivial.

## Milestones
- **D1. Order collapse beyond t = 1.** Exhaustive enumeration at n ≤ 12 for t = 2, cap 2, doses {1, 2}. Kill: a solution of the count constraints that no lived order reaches.
- **D2. Polymorphism census.** Enumerate about 100 small discrete rules, derive Γ_R, decide polymorphisms (Schaefer classes or a Siggers search), and compare with measured solver cost at n = 60–240 on random curricula. Kill: a polymorphism-free rule that is polynomial on random curricula (BSF is the first suspect), or a three-ingredient rule with a polymorphism.
- **D3. Networks.** Binary-synapse networks (N = 100–400) under three rules: error-gated, potentiation-only and all-or-none; the same with graded doses; Willshaw clipped Hebbian. Measure history-recovery cost, the load threshold and the cue (recall) threshold. Kill: the first rule leaks its history polynomially, or the graded rule is just as hard.
- **D4. Lean.** Order collapse for the t = 1 family at every k, the three-ingredient necessity, and the map to the CSP.
- **D5. Paper.** The source-index lower bound H∞(P | W).

## Honest odds
- **The theorem itself:** about 50–55 % that it holds for a natural infinite class; about 25 % that it reaches a realistic perceptron rule.
- **Recognition:** 5–10 % that it is recognised as a breakthrough, mostly outside cryptography. Biological confirmation is outside in-house scope.
