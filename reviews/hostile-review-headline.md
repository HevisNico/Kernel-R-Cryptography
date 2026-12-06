# Hostile review: "Learning that ends by itself in a state computed before the run, and whose path no one can forge: weights that prove their own training."

Reviewed: `kernel-r-cryptography` @ `research/lived-commitment` HEAD `91f92d4` (README was rewritten during the review; line numbers refer to the HEAD version), `PAPER.md`, `learning-manufacture/RESULTS.md`, `lean/{GoldKey,OrderGoldreich,OrderNecessity,Plurality}.lean`; `kernel-R` @ `research/history-rewrite` (README, `research/network-stability/THEOREM.md`, `research/order-necessity/{THEOREM.md,Lean/}`).

Severity: **fatal** = a referee rejects the sentence as stated; **serious** = it has to be fixed before the claim is defensible; **minor** = wording or bookkeeping.

---

## A. The sentence glues incompatible results

### 1. FATAL: "computed before the run" and "no one can forge the path" are mutually exclusive in the same Lean model

**Evidence.**
- The kernel-R sense of "computed before the run" is order-independence. kernel-R README: "the final memory does not depend on the order of the pulses … computed before the network is run, from measurements made cell by cell". Its Lean form in the very model GoldKey uses is `OrderNecessity.final_eq_formula` / `fair_run_converges` / `fair_final_unique` (`lean/OrderNecessity.lean` l.330–426). All of them assume **`NoCompetition K`**.
- The contrapositive is in the same file, `order_trace_needs_competition` (l.428): if two reachable finals differ, some cell saw competition.
- Unforgeability needs several reachable finals: a secret exists only if the order matters (`Plurality.unguarded_no_secret`, and GoldKey's race cells). So it **needs competition**. In GoldKey, at race cell `R i false` the pulsed sets `{rC i false}` (lesson A_i) and `{rL i false, rC i false}` (lesson B_i) intersect and are distinct. That is competition by definition (`Competition`, l.132).
- So in the one model where both halves can be stated, the order-independent formula never applies to a key, and every curriculum where it does apply has **no secret**: every fair order is a valid path, so forging is trivial.
- The only sense in which a GoldKey state is "computed before the run" is "computed from the secret order", i.e. `soundness`: `final h = post (f (xOf h))`. That holds for *every* deterministic system (the forward map of any OWF). README l.18 ("the lived training fixes the final weights, which can be computed in advance") equivocates between the two senses.
- For the natural key the repo itself measures the opposite of "computed before the run": re-living a random order gives back W with probability ≈ e^{−0.38n} (README l.73, PAPER l.180). The state is *not* predictable from the curriculum. It is the order's hash.

**Fix.**
- Drop "in a state computed before the run" from any sentence that also claims unforgeability, or replace it with "easy to compute from its history". That is the one-wayness forward direction, and it should be named as such.
- Add the dichotomy as a theorem. It is a selling point, not a weakness. Proposed Lean statements (a few lines on top of existing lemmas):
  ```lean
  -- (i) no competition ⇒ no secret: every fair order of K is a valid path to the formula
  theorem no_secret_without_competition (nc : N.NoCompetition K) (σ : FairOrder K) :
      ∃ m, ∀ i, m ≤ i → N.run σ.lesson i = N.formula K          -- = fair_run_converges
  -- (ii) the Goldreich gadget has competition (so (i)/kernel-R prediction do not apply)
  theorem goldNet_competition (i : Fin n) :
      (net P S).Competition (curriculum n) (Kind.r i false).idx
  ```
- Then the honest one-liner is: *"Order-independent prediction (kernel-R) and secret history are exclusive: a history can be secret only where lessons compete, which is exactly where kernel-R's prediction theorem stops."*

### 2. FATAL: the two halves are proved in different models, and the README says "kernel-R established the first half" (l.5)

**Evidence.** The kernel-R headline rests on three different objects, none of which is GoldKey's network:

| Half | Model | Premises | File |
|---|---|---|---|
| cell stops by itself | native continuous cell | cell laws | kernel-R `research/recursive-learning/native/Training/TrainingLoop.lean` (`stop_training_exists`) |
| network memory finite, order-independent, freezes | **dated guarded network** (`NetworkStability`: two port counters plus a recovery counter, reserves Q, MARK interleaving, certified reads with room) | "the clean read of each occurrence must survive the other's write footprint" (`network-stability/THEOREM.md`), i.e. no competition | `DatedNetwork.lean` (`dated_network_memory`), `PerpetualFeedback.lean` |
| analog ↔ network | native refinement | **rings only** (three classes) | `NativeRingRefinement.lean` etc. |
| GoldKey / OrderGoldreich | **`OrderNecessity.Net`**: idealised, atomic, cap 1, θ ∈ {0, 1, 5}, no recovery, no timing | competition required | `lean/OrderGoldreich.lean` |
| natural key | **standalone greedy Finset model**, "independent of `OrderNecessity`" (`Plurality.lean` l.8) | none | `lean/Plurality.lean` |

- The GoldKey race violates kernel-R's tie/interleaving premise by construction, as shown in attack 1.
- `OrderBridge.lean` links `OrderNecessity.Net` to `Layered.Cell` only for a single cell, in the no-competition formula (`final_is_stop`).
- No proved bridge exists from the analog cell to a DAG with θ = 0 merge cells and θ = 5, cap 1 minterm cells. kernel-R's own `THEOREM.md` even states θ_c > 0, while the Goldreich gadget uses θ = 0.
- So "established the first half" is false for the object that carries the second half.

**Fix.** Replace README l.5 with:

> "kernel-R proves, for networks without competing lessons, that learning stops by itself at a state predictable before the run. This repository works in the same idealised guarded model (`OrderNecessity.Net`), in the opposite regime, with competing lessons. There the run still stops by itself (`run_final`, no premise), but the state depends on the order, and recovering an order from the state is as hard as inverting a one-way function. The analog-cell results of kernel-R do not cover these networks."

Also cite `OrderNecessity.run_final` explicitly for "ends by itself". It holds for any `Net` with a cap, no premise, so it is the *one* part of the first half that does transfer.

---

## B. "Path", "forge", "no one"

### 3. FATAL: what is hard is a projection of the path (n bits, or a set of lessons), not "the path"; and "its path" is not determined by the weights

**Evidence.**
- GoldKey: `pre_congr` / `soundness` show that the final depends on `h` only through `xOf h`, the first letter of each pair.
  - The order between pairs, the second letters, the number of extra presentations and everything after E are free.
  - Distinct preimages x′ with f(x′) = y give further, unrelated valid paths.
- Natural key: `cover_reachable` / `secret_iff_cover`. The valid secrets are exact covers: P first, *then the rest in any order*. In the hard window c ≥ 4 there are many covers (README l.73). The repo's own slogan is "the state keeps the content and erases the authorship" (README l.50).
- So the weights do **not** single out "their own" training. They certify that *some* member of an equivalence class was lived.
- The uniqueness theorem (README l.55, "the lived history is the only one") is wrong as worded. Below c₁ the **kept set P** is unique, not the history: the number of orders yielding P is huge. And c₁ ≈ 3.65 lies below the hard window (c = 3 is "exposed"). Where the kept set is unique the key is partly broken; where it is hard it is not unique.

**Fix.**
- Replace "whose path no one can forge" with "from which no efficient algorithm can recover *any* admissible history".
- Replace "the lived history is the only one" with "the lived kept-set P is the only exact cover (orders producing P remain many)".
- Remove "own" (see attack 12).

### 4. SERIOUS: second-path forgery is trivially possible in GoldKey for random wiring, and one-wayness does not give second-preimage resistance

**Evidence.**
- The README table (l.31) treats "second path" as open only for natural keys. For GoldKey it is *refuted* for the natural parameter choice.
  - With m = n and S uniform, each input bit is read by no output with probability (1 − 1/n)^{5n} ≈ e^{−5}.
  - Expected free bits: 0.85 at n = 128, 3.4 at n = 512. P(at least one) = 0.57 at n = 128 and 0.97 at n = 512.
  - Flipping a free bit gives x′ ≠ x with f(x′) = f(x): a second admissible path to the *same* weights, computed in O(n) by anyone who holds one path.
- With the XOR-AND predicate P5 = x₁⊕x₂⊕x₃⊕x₄x₅, an input that only occurs in AND positions whose partner is 0 is also free. `hS` only excludes constant tuples, so repeated indices also leave slack.
- Second-preimage resistance is a strictly stronger property than one-wayness. Goldreich's f is not conjectured to have it.
- A **malicious trainer** can do more. They can choose x with many free bits and later claim either history. That is the equivocation attack that Thudi et al. 2022 mount against SGD (proof-of-unlearning), here at zero cost.
- For natural curricula, B1 (RESULTS l.274–304) shows that a cheater who builds its own key around a switch obtains two openings at ≈ 0.02–0.05 bits per port.

**Fix.**
- State explicitly: "GoldKey gives inversion hardness only; it gives no second-path resistance and no binding against the trainer."
- Require S such that every input is read, and say that this still does not imply second-preimage resistance.
- **Test to add:** a script that, for keygen at n ∈ {128, 512, 2048}, reports the fraction of keys with a free bit and outputs a verified second admissible history (both replayed through `final`).

### 5. SERIOUS: "no one can forge" is unconditional wording over a conditional, average-case, parameter-dependent statement

**Evidence.**
- `key_exists_iff` / `key_gives_preimage` hold for **every** P and S with `hS`, including P linear (Gaussian elimination inverts it) and P = a dictator.
- The hardness is Goldreich's *conjecture*, which only holds for specific regimes:
  - random (expander) S;
  - m = n, or slightly superlinear;
  - a predicate that is not correlated with 1–2 of its inputs. Bogdanov–Qiao 2009 break those at m ≥ Kn.
  - Degree-d predicates fall to linearisation at m ≳ n^d.
  - Lower bounds are known only against myopic backtracking (Cook–Etesami–Miller–Trevisan 2009, Itsykson 2010). See Applebaum's survey (2016).
- The equivalence holds only on the keygen distribution, with x uniform and secret (PAPER §3.3). Weights from a structured or low-entropy order are not protected: post(f(0)) is "forged" by guessing 0.
  - The repo's own leaky-order run shows how fragile natural orders are: indexing lessons by lived order lets CaDiCaL replay them with 0 conflicts (RESULTS l.441).
- The AIK route to "any standard OWF" needs per-output predicates. PAPER l.120 says this is "routine, but it is not formalised".
- "Tight" is a paper argument. Lean has no cost or probability model; `honest_length` only bounds a length.

**Fix.** Use this wording everywhere: "assuming Goldreich's function with predicate P5 and uniformly random 5-uniform wiring at m = n is one-way, no polynomial-time algorithm, given (S, P, post(f(x))) for uniform secret x, outputs an admissible history ending at post(f(x)) except with negligible probability". Move "tight with linear-time maps" out of the "Proved in Lean" table (README l.48) into "proved on paper".

### 6. SERIOUS: natural-curriculum unforgeability is measured on small instances, and the record contradicts itself

**Evidence.**
- Complete solvers on natural keys reach only n ≤ 240 at a budget of 2·10⁶ conflicts, with 4–6 instances per cell (PAPER §6.2, §7). Message passing reaches n ≤ 1,500. The planted *regular* X3C results (n ≤ 600) are a different ensemble.
- Partial leakage is measured:
  - top-|P| recovery of 30 % against a 12 % base rate (c = 4);
  - a planted-versus-null distinguisher with AUC → 0.99;
  - BP-phase CDCL gives a 2–4× gain;
  - algebraic attacks were not tried;
  - "80-bit needs n in the thousands".
- README l.29–31 says "exponential-looking", while README l.84 says exponential and polynomial growth are not separated. PAPER Abstract/§7 says "exponential-looking"; an earlier README version said "measured as exponential".
- **Internal contradiction.** README l.31 says that above c₁ "second paths exist and our attacks find them with only about 0.015–0.03 bits per port of work (B1)". README l.73 and PAPER l.181 say "knowing the lived one does not help find another … as long as from scratch". Theorem 5.2 says every other cover is ≥ 54 % away.
  - B1 measures a *different* problem: a switch on an unplanted curriculum, chosen by the cheater. It is not a second cover of a given P.
  - The README conflates them.

**Fix.**
- Rewrite README l.31 as: "Given P: measured as hard as inversion (§4.4) and provably far (Thm 5.2). For a cheater who builds the key: equivocation at ≈ 0.02–0.05 bits per port (B1), so the trainer is not bound."
- Never write "no one" for natural curricula. Use "no attack among those tried (list) succeeded at n ≤ 240 (complete solvers) / ≤ 1,500 (message passing)".
- **Test:** publish a preregistered challenge set (curriculum and W at n = 2,000 and 4,000, c = 4.5, commitments to P), with a deadline and a solver budget. This is the only way to turn "measured" into evidence a cryptographer accepts.

---

## C. Threat model versus the proof-of-learning literature

### 7. SERIOUS: this is a proof of *knowledge of a preimage*, not proof-of-learning, and the PoL threats are only partly addressed

Map of the threats:

| Threat | Literature | Addressed here? |
|---|---|---|
| Spoofing: given W (someone else's), produce a valid transcript more cheaply than training | Jia et al., IEEE S&P 2021; Zhang et al. "Adversarial examples for PoL", S&P 2022; Fang et al., EuroS&P 2023 | **Yes, in the idealised model.** Bit-exact replay (whole doses) removes the verification tolerance δ that Zhang et al. and Fang et al. exploit. This is the strongest honest selling point, and it should be said in these words. |
| Cost asymmetry: PoL certifies that *training effort* was spent | Jia et al. | **No.** The honest "training" is 2n + 1 lessons in linear time, with no data, loss or generalisation. The curriculum {A_i, B_i, E} is identical for everyone; "training" means encoding n uniform bits as an order. It is a key generator presented as training. |
| Forging / which-data provenance: other data reach the same weights | Thudi et al., USENIX Sec 2022; "Unrolling SGD", EuroS&P 2022 | **No, and the repo proves the negative.** Plurality and authorship erasure (natural key) and free bits (GoldKey, attack 4). The weights do not say which history was lived. |
| Self-generated (weights, path) pairs | — | Trivial and legitimate. Holding a valid pair proves nothing beyond knowing *that* pair. |
| Stolen or replayed transcript | Jia et al. (signatures, timestamps) | **No.** Verification reveals the path. The path *is* the secret x, so after one verification everybody can "prove" it. The proof is one-shot and transferable. |
| Observation during training | — | **No.** The intermediate state `pre cnt x` holds x in clear on the `rL` ports (OrderGoldreich l.429–434) until E saturates them. The lesson stream itself is x. Any observer of the run, or any checkpoint (PoL transcripts *are* checkpoints), leaks the secret. |

**Fix.**
- Replace "weights that prove their own training" with "a state for which exhibiting any admissible history is proof of knowledge of a one-way preimage".
- Add a non-transferable mechanism: a zero-knowledge proof of knowledge of an admissible h with `final h = s`. This is an NP relation, so it is generic. Compare zkPoT: Garg et al., CCS 2023; Abbaszadeh et al., CCS 2024. Alternatively, state that it is one-shot.
- Add the training-observation leak to "does not give".

### 8. SERIOUS: "ends by itself" in GoldKey depends on an external arbiter

**Evidence.**
- `soundness` is proved only for `Admissible h`: E appears only after every pair has had ≥ 2 presentations (OrderGoldreich l.661).
- A fair run of {A_i, B_i, E} with an early E does stabilise (`run_final`), but at a state that is not characterised and is not post(f(x)).
- For transcript verification this is harmless, since the verifier checks admissibility syntactically.
- For the "device" or "learning by itself" reading it is not: the order is policed from outside. The arbiter-free interface is exhaustive BFS only, at n ≤ 5, m ≤ 2 (PAPER l.128).

**Fix.**
- Say "under a phase discipline (E last)".
- Either prove `final_nonadmissible_not_post` (no history that violates admissibility reaches any post y with xOf not a preimage), or formalise the "two-line detector" interface in Lean.

### 9. SERIOUS: write integrity is misplaced in the text

**Evidence.**
- README l.38 and l.78 say "The Goldreich equivalence assumes … write integrity". It does not. `key_gives_preimage` / `preimage_gives_key` are statements about histories and need no seal.
- Write integrity is needed for exactly the *other* reading: "a device holding these weights was trained". Without it, anyone writes post(y) directly, since the weights are public numbers.
- It is a hardware assumption that the paper concedes is violable (FIB, e-beam, UV, l.396).

**Fix.**
- "The equivalence (path ⇔ preimage) needs no physical assumption."
- "The step from 'a genuine device holds s' to 'someone lived a path to s' needs write integrity, which is assumed and not established."
- Under that assumption, the *device*, not the weights, is evidence that a path was known to *someone* at *some* time.

---

## D. "Weights", "learning", coverage

### 10. SERIOUS: "weights" invites a neural-network reading that the object cannot carry

**Evidence.**
- GoldKey's public state is `post y` (OrderGoldreich l.437). Every race and minterm port is 1, every merge port is 0, and only the 2m readout ports carry information, which is exactly y.
- So the "weights" are literally a copy of f(x) padded with constants. The natural key's "weights" are a subset W of ports (one bit per port).
- Integer gains in {0, 1}, an idealised atomic cell, no data, no loss.
- README l.38 admits "not gradient descent", but the headline does not.

**Fix.** Replace "weights" with "the learned state (integer gains) of an idealised guarded network", and keep "weights" out of the headline.

### 11. SERIOUS: the coverage claims overstate Lean

| Claim (README) | Actual status |
|---|---|
| l.48 "reduction is tight with linear-time maps" in the Lean table | paper (no cost model in Lean) |
| l.10 "the first two [ingredients] are proved necessary in Lean" | in the standalone greedy model only, and monotonicity only for **free** erasures (`reset_*`). Public erasure steps are not formalised (README itself, RESULTS l.395). There is no necessity theorem in `Net`. |
| l.10 "Sufficiency is proved for the Goldreich-wired curriculum" | not sufficiency of the law. The hardness is imported from Goldreich. The law supplies an NC⁰ evaluator plus order races plus saturation-erasure. "Sufficiency" of ingredients in general is open (PAPER §9.3). |
| l.50 natural key in Lean "of a natural learned key" | standalone Finset model. The single-cell θ = 1, cap 1 `Net` ≡ greedy is paper and the X3C check (6,000 instances). |
| "first half … machine-checked" | different models (attack 2) |
| uniqueness / isolation | paper, with numerical Stirling constants, in the planted/configuration model. Natural-to-planted transfer is measured. |
| plurality above c₁ | conjecture. The second moment is numerical and not interval-certified. |
| whole doses necessary | simulation (M1b), n ≤ 360 |
| OWF-completeness via AIK | per-output predicates not formalised |

**Fix.**
- Add the bridge theorem `greedy_eq_net : (singleCellNet θ:=1 cap:=1).final c = M2.W c` so that Plurality is about the guarded model.
- Move the rows above to the right column.
- Reword l.10 as: "The guard and forward-only writes are necessary in Lean in a single-cell model with free erasures; whole doses are necessary in simulation. For one designed curriculum, the law suffices to *embed* a one-way function."

### 12. MINOR → SERIOUS in combination: the words "prove", "own", "no one"

- **"prove":** in cryptography a proof system has completeness, soundness and usually zero knowledge. Here the "proof" is revealing the witness, which is one-shot and transferable (attack 7). The weights themselves prove nothing; the transcript does.
- **"own":** the weights erase authorship (README l.50) and admit trainer-chosen equivocation (attack 4).
- **"no one":** unconditional universal, against a conditional, average-case, PPT statement (attack 5).

**Fix.** Use "exhibiting a history proves knowledge of a one-way preimage", "for a uniformly random secret order", and "no efficient adversary, assuming …".

### 13. MINOR: "from the final weights alone" (README l.5)

The natural key's public key is (curriculum, W), and the curriculum is required (`ValidSecret c w P`). GoldKey also publishes (S, P). **Fix:** "from the final state and the public curriculum".

### 14. MINOR: the gadget uses cells kernel-R does not have

The gadget uses θ = 0 merge cells (they fire whenever pulsed and never write) and θ = 5 > cap = 1 minterm cells (`CapSuffices` fails). kernel-R's order-necessity `THEOREM.md` assumes θ_c > 0, and kernel-R's `OrderHidden.behaviour_hides_history` assumes `CapSuffices`. **Fix:** say that the gadget uses OR/AND cells outside the parameter range of the kernel-R analog campaigns.

### 15. MINOR: commitments verified by re-living (PAPER §3.4) need f injective

Goldreich f at m = n is not injective (attack 4). Binding is therefore false for the keygen distribution as specified. **Fix:** delete it, or restrict to an injective local function and state the assumption.

---

## Proposed unattackable sentence

> **In an idealised guarded learning network, the learned state is reached by itself and is easy to compute from the history that produced it. For a Goldreich-wired curriculum, recovering *any* admissible history from that state is exactly as hard as inverting Goldreich's one-way function: a machine-checked equivalence.**

One-line variant for a banner:

> **A learned state that is easy to compute from its history, and, for a designed curriculum, provably as hard to trace back as a one-way function is to invert.**

### Scope statement (one paragraph)

The model is `OrderNecessity.Net`, kernel-R's idealised atomic guarded network: integer gains, cap 1, whole doses, no timing, no analog bridge for these networks. It is not a neural network and not kernel-R's analog cell.
- **Machine-checked in Lean** (no `sorry`, standard axioms):
  - every fair run stops by itself (`run_final`);
  - every admissible history (E last) ends at post(f(x)) for its race-determined input x (`soundness`, `final_hiding`);
  - any history to post(y) yields a preimage of y and conversely (`key_gives_preimage`, `preimage_gives_key`), for every wiring and predicate.
- **Paper argument:** tightness and linear-time conversions on the keygen distribution (uniform secret x). Hardness is *conditional* on Goldreich's conjecture for predicate P5, random 5-uniform wiring and m = n (or, via AIK, on any OWF in ⊕L/poly, not formalised).
- **Inversion only:** the result gives no second-path or binding guarantee. With random wiring, a holder of one history can produce another, and a trainer can equivocate.
- **What the transcript proves:** exhibiting a history proves knowledge of a preimage. It does not prove training effort, data provenance or authorship. It is one-shot and transferable unless wrapped in a zero-knowledge proof, and the lesson stream leaks the secret to anyone who observes training.
- **Write integrity** (assumed, not established) is needed only to read a *device's* state as evidence that a history was lived.
- **Order-independent prediction excluded:** kernel-R's prediction theorem (order-independent, computed from the curriculum) provably does not apply to these networks. A secret history requires competing lessons, which is exactly where that theorem's premise fails.
- **Natural random curricula** are a separate ensemble (standalone Lean model: secrets = exact covers). Their hardness is measured only: n ≤ 240 complete solvers, n ≤ 1,500 message passing, c = 4–5; c = 3 is broken. It is not reduced to any standard assumption.
