# THE key: a sealed lived Goldreich key, refined to the native cell

Crypto analyst, 2026-12-06. Companion file: `lean_map.md`. Scripts are in this folder.

## Verdict first

The best key these results support is **GoldKey, behind a sealed lesson interface, with its one-wayness carried down to the CELL.md physics.** I call it the Sealed Lived Key (SLK).

As cryptography it is a one-way-function key, so it lives in Minicrypt. It does **not** offer any functionality that existing keys lack: identification and Lamport/Merkle signatures already follow from any OWF.

What it can offer, and nothing else does, is a **kind of assurance**:
- a tight reduction to a studied average-case assumption, stated about *all executions of a continuous-time physical law* in a fabrication box;
- paired with a machine-checked impossibility: competition-free learning matter holds no secret at all.

The only candidate in this material with genuinely new functionality was lossy curriculum PKE. Its anchor trapdoor dies in the census I ran tonight (§4).

## 1. Construction

**Public parameters.**
- n, m = n, and the predicate P5 = x₁⊕x₂⊕x₃⊕x₄x₅.
- A random 5-uniform wiring S, rejected and resampled when some input bit is unread (free bits give second histories) or when some S_j' ⊆ S_j (see §3).
- A fan-in-3 native re-gadget G'(S, P) (M3) behind the front-end F of `interface/iface.py`:
  - one external line per lesson symbol;
  - ≥2-line garble detectors;
  - a tamper latch.
- A ±0.3% parameter box.

**Keygen.**
1. Sample a uniform x.
2. On a blank genuine body, live `honest x`: 2n pair lessons, then E, spaced at least 24 time units apart.
3. pk = (S, P, y), where y is the readout of the terminal rest state. In `Net` that state is `post (f x)`.
4. sk = x, which is the lived order (`xOf`).

The body itself may be kept as a *lived token*.

**Uses.**
- (a) Identification: reveal x once, or prove knowledge of it in zero knowledge.
- (b) Lamport one-time signatures: 2ℓ gadget keys.
- (c) Under write integrity, a genuine body in state post(y) attests that someone knew a preimage of y when it was written.

## 2. Security statement and what Lean already gives

**Target theorem ("Physical Headline").** For every θ in the box and every input schedule σ on F's physical lines (any subsets, any timing), consider any complete native execution from birth that ends at rest with a readout passing the public 01/10 check. Then y ∈ range f, and a preimage is computable from σ in linear time.

Conversely, `honest x` has a unique terminal state with readout f(x).

The dichotomy side: in every competition-free native net, the terminal dose vector equals `formula K`.

**Assumptions.**
- Goldreich's conjecture: P5, random S, m = n.
- Write integrity: the body changes only through F. This is a hardware assumption that the work does not establish. It is weaker than the usual secure-element assumption, because reads stay fully open and the device holds no secret.

**Already proved.**
- In `Net`: `soundness`, `final_hiding`, `key_gives_preimage`, `preimage_gives_key`, `key_exists_iff`, `public_key_inj`, `headline`, `prediction_excludes_secret`.
- Natively:
  - uniqueness of complete executions (`observational_unique_of_strip`, `every_finite_chain`);
  - fabrication-free dose counting (`same_memories_of_same_birth_and_counts`);
  - one-port silent and firing legs;
  - two-port reads.

**Missing.**
- M1–M5 from the council list: batch lesson, exponential score, fan-in, intra-lesson timing, and the b band.
- Two items I add:
  - **M6, interface confinement.** No Lean theorem covers F, and the raw gadget is forgeable (§3).
  - **M7, leakage.** Latency and the asymptotic E residue are not covered.
- A cost and probability model. Tightness is proved on paper only.

**Honest scope.** One-shot (revealing x reveals the secret), inversion only, no binding. Observing keygen leaks x.

## 3. A finding tonight: M6 is load-bearing

`IsKey` quantifies only over curriculum histories (`Lsn`) that are `Admissible`. On the **raw** `OrderGoldreich.net`, anyone can reach `post y` for **every** y, including y outside the image of f. The schedule uses only single-line lessons:
1. {c i} on every i, to train both rC rails;
2. {a i} and {b i}, to train both rL rails;
3. {c i} again, to train every minterm port; hS keeps every minterm silent during this step;
4. for each output j, one 5-line read encoding any local u with P(u) = y_j.

Check: `forge_raw_gadget.py`, exact `Net` semantics, n = 6–9. The forgery succeeds in 230 of 256 cases. All 26 failures have S_j' ⊆ S_j, which is negligible at large n.

The Lean theorems are correct. But the sentence "given write integrity, objects unclonable under full read access exist iff OWF exist" holds only behind an interface that confines lessons. Today that interface is a BFS result at n ≤ 5, with no proof and no timed simulation. Natively the attacker also controls timing on each line.

## 4. The candidates

**(i) One-wayness machine-checked from the native cell.**

What it buys beyond a verified SHA-256 circuit:
1. **Model depth.** The verified object is a hybrid-ODE law under all executions and every device in a box, not a Boolean netlist. The digital abstraction is *proved*, not assumed.
2. **The assumption.** It is a studied average-case assumption with a two-way tight equivalence. A verified *Goldreich* circuit would also have this; a verified SHA circuit would not.
3. **A converse no circuit result has.** The same law provably cannot hide anything without competition. That is a security-boundary theorem for physical memories.
4. **Fabrication-independence.** The state is a canonical function of the history, which kills the δ-tolerance spoofing attacks on proof-of-learning. A flip-flop also has exact states, so this is not unique.

**Cryptographic content added: zero.** The auditor's "thin" is correct. I choose (i) because it is the only route where most of the work is already proved and the result is a real first.

**(ii) The cell's present as the one-way function.** This reduces to (i).
- Natively, "firing writes nothing" *is* the present: z′ is gated by P = READY, and the trigger's ERROR window falls in FAST.
- So the present is already the physical carrier of the race in M1, not a new source of hardness.
- As a standalone OWF it dies twice:
  - one cell's state is a handful of bits (3 z levels and ≈10 b doses), so brute force works;
  - continuous timing only adds inverter freedom.
- `memory_of_section_covers` shows the final depends on timing only through section counts.

**(iii) Lossy curriculum PKE with an anchor / recall-threshold trapdoor.** Killed in its anchor form (`anchor_test.py`, n = 1500, 8 trials per point, c_total ∈ {3.9, 4.5, 5}, α ∈ {0.2, 0.33}):

| Measure | Value |
|---|---|
| Share of the kept packing P made of anchors | 4.5–10% |
| P(an anchor inside W was kept) | 0.11–0.15 |
| Peeling from W given the **true** kept anchors (oracle) | recovers nothing beyond the anchors; success 0/8 at every point |
| Same peeler given a random 40% of P | success 8/8 at c ≤ 4.5; 2–3/8 at c = 5 |

The last row confirms the recall threshold.

The obstruction is structural:
- A random order treats every lesson the same, so any hidden family is kept at its base rate.
- A disjoint family has at most n/3 lessons, which is ≈7% of the curriculum.
- Adding planted structure only *adds* exact covers, so the trapdoor ensemble inherits the lossy ensemble's plurality.
- Switches are findable at ≈2^{0.02n}, which caps any mode-distinguishing gap.

Families 2 and 3 (peelable layer, hidden processing order) are untested but face the same symmetry. Impagliazzo–Rudich adds a barrier: nothing that draws its hardness only from the Goldreich/OWF structure gives PKE black-box. Any PKE must use the planted-hypergraph structure itself, which is ABW-class: 2^Õ(√n) risk.

**(iv) Anything better?** Two hardware-model primitives:

1. *One-shot witness register* (`OrderKey`, extended from 3-CNF to the 5-CNF of "f(x) = y" over x alone, with no auxiliary variables).
   - X ↦ Y in one read iff the read encodes a preimage.
   - Any wrong moving read bricks Y forever (`tamper_forever`).
   - It is a tamper-evident "first correct attempt" log.
   - It adds nothing for high-entropy x. For a low-entropy PIN it is useless, because φ_y is public and can be attacked offline.
2. *One-time signing token* from `OrderOTM`.
   - Classically this is Goyal et al. TCC'10 / GKR08 with learning as the token.
   - The six "0+ margin" designs probably fall to the native latency leak; the nine cap-clipping designs might survive.

Neither beats SLK on grounding.

## 5. Decisive cheap tests

- **T0 (done).** Raw forgery. Result: M6 is necessary.
- **T1 (native, about 2 days, decisive).** Run the event-exact simulator (`dichotomy/read-at-entry/cell.py`) on a sealed n = 3, m = 1 fan-in-3 gadget. Adversarial *timing*: staggered and overlapping arrivals on F's lines, pulses into presents, partial-dose cuts. Also run the M1 census: simultaneous 2- and 3-port pulses from rest, across the box and the full b range [0.08, 1.1], on the gadget's gain grid.
  - **Kill:** a timed schedule ends at a readout that passes the check with y ∉ range f or xOf ≠ race bits. Also a kill: a non-dichotomous batch pulse (a partial or interfering ERROR), or a reachable G inside every margin around ≈1.614.
- **T2 (Lean, about 1–2 weeks).** Formalise F in `Net` and prove `key_gives_preimage_F` over all histories on F's line subsets, with no `Admissible` hypothesis.
  - **Kill:** a counterexample at n = 6–8 (extend `bfs.c` first), or the absence of any monotone confinement.

If both pass, attack M1, then the ScoreNet re-proof (M2), M3, and M4: the council's estimate of 3–5 months.

## 6. Odds (SLK)

| Outcome | Probability |
|---|---|
| Completion of the Physical Headline including M6 | ≈30% |
| **Major** (strong formal-methods / hybrid-systems paper) | ≈20% |
| **Major+** (recognised at a security venue as a new kind of assurance) | ≈5% |
| **Revolutionary** | ≈1.5% |

I agree with the auditor's ~2%. A key with genuinely new functionality from this material is ≤1% at present.
