# Auditable without receipt: asymmetric membership for guarded learners

Date: 2026-12-09. Lean: `lean/ReceiptFree.lean` (in `Audit.lean`; no `sorry`, no `native_decide`,
standard axioms only). Model of `OrderDegeneracy.lean`: dose 1, threshold `t`, cap `C`, ports `α`,
lessons `Finset α`, a curriculum is a multiset of lessons, `run t C 0 h` replays a history `h`.

**Candidate primitive.** For a guarded learner, the absence of a lesson `T` from a trained state
has a certificate of a few bits (one zero port), while its presence, in the strong sense "`T` was
necessary to reach this state", has no short certificate unless NP = coNP. The question is whether
this asymmetry survives an audit protocol that commits the order of training.

**Verdict.** It does not survive the committed order. The two properties exclude each other:
with a free order, absence is certified in `O(|T|)` reads and presence is coNP-hard to certify;
with a committed (or public random) order and public data, presence is decided by one replay, so
anyone who can replay holds a receipt. Receipt-freeness exists only where the order is not fixed
by the audit, and only for lessons without a private port (worst case, conditional on NP ≠ coNP).

## 1. The game

**Roles** (abstract, in the definition only).
- *Trainer*: chooses a history (an order of the curriculum), runs the learner, publishes the final
  state. Knows its lived history `h` and its writer set `S`. May reveal anything it knows.
- *Data owner*: holds a lesson `T` of the curriculum.
- *Auditor / coercer*: wants a certificate. For absence (the owner asks "was my lesson
  unlearned?") the auditor is the verifier. For presence, the coercer demands that the trainer
  prove that `T` was used ("show me that this content shaped your model"); receipt-freeness means
  the trainer cannot comply, even willingly.

**Public.** The curriculum `c` (multiset of lessons) and the final state `g : α → ℕ`. In the
committed model also the order `π` (committed before training, or drawn from public randomness
after the data are committed, as in `sgd-forgery/protocol/README.md`, section 5). In the
private-data setting of the zero-port check only the ports of `T` are read.

**Order models.**
- *Free order*: every order of the curriculum is admissible. A past of `g` without `T` is any
  order of `c.erase T` that ends in `g` (`Deniable` in `Deniability.lean`).
- *Committed order*: `π` is fixed and duplicate-free (one epoch, exact duplicates banned). The
  admissible histories without `T` keep the committed order of the rest: sublists of `π` whose
  multiset is that of `π` minus one copy of `T` (`CommittedAdmissible`). The public random order
  of the protocol is a committed order the trainer did not choose; for certificates it behaves the
  same.

**Absence certificate.** A port `p ∈ T` with `g p = 0`. Verification: one read.
- Sound for every history, every threshold, every continuation: `not_written_of_zero`
  (`OwnerCheck.lean`); with direct upward writes `mrun_not_written_of_zero`; for signed learners
  on split counters `counter_zero_port` (`ZeroPort.lean`).
- Complete for the position that reads only the ports of `T`: `zero_port_complete`,
  `zero_port_exact` (`ZeroPort.lean`): reading the ports of `T`, "`T` certainly not written"
  holds iff some port of `T` reads 0. A verifier reads at most `|T|` ports; the certificate itself
  is the index of the zero port, `⌈log₂|T|⌉` bits.

**Presence.** `T` is *undeniable* (present) at `(c, g)` when no admissible history without `T`
reaches `g`. In free order: `Undeniable t C c g T := ¬ Deniable t C c g T`. In committed order:
no `CommittedAdmissible` history reaches `g`. Undeniable is stronger than "written": a lesson can
write in the lived history and still be deniable (another set of lessons reaches the same state).

**Receipt.** A string `w` of polynomial size and a polynomial-time verifier `V(c, g, T, w)`
(plus `π` in the committed model) such that `V` accepts only if `T` is present (soundness) and
some `w` is accepted whenever `T` is present (completeness). The trainer may build `w` from
anything it knows, its lived history included. A model is *receipt-free* for a class of
instances if no such pair exists for that class.

## 2. Lean results (`lean/ReceiptFree.lean`)

**(a) Presence is the complement of deniability.**
- `undeniable_iff_no_history`: `T` undeniable iff no order of `c.erase T`, replayed from 0,
  ends in `g`.
- `undeniable_writer` (`t ≤ C`): an undeniable lesson writes in every lived past of `c` that ends
  in `g` ("`T` was necessary").
- `undeniable_witness_iff_noExactCover`: on the witness gadget of `Deniability.lean` (`t = 1`,
  curriculum `W ::ₘ c0`, lessons of `c0` nonempty inside `W`, state "one dose on `W`"), `W` is
  undeniable iff `c0` has no exact cover of `W`. `witness_presence` adds that this state is lived
  with `W` as its only writer, so an honest history is in hand.

Complexity (on paper). Undeniability is in coNP: its complement has the certificate `(S, order)`,
checked with `lived_iff`. With 3-port lessons the gadget is X3C, so deniability is NP-complete
(`deniable_witness_iff_exactCover`) and undeniability is coNP-complete. A receipt system for
free-order presence would put the complement of X3C in NP, hence NP = coNP. Since the gadget hands
over a lived history with `W` as writer, the trainer's knowledge does not help: the reduction maps
every X3C instance to a gadget the trainer could have lived.

**(b) The lived history is not a receipt (free order).**
- `lived_writer_deniable`: curriculum `{W, {0}, {1}}`, `W = {0, 1}`, `t = C = 1`. The history
  `W, {0}, {1}` is lived with `W` as writer, and `W` is deniable (`{0}, {1}` reach the same state).
- `lived_writer_not_undeniable`: hence "a lived history writes `T`" does not imply "`T` is
  undeniable". The lived history certifies that a past with `T` exists, not that `T` was needed.

**(c) Committed order: presence is a replay.**
- `committed_admissible_eq`: for a duplicate-free `π`, the only admissible history without `T` is
  `π.erase T` (uses `List.Nodup.perm_iff_eq_of_sublist`).
- `committed_deniable_iff_replay`: for **any** deterministic learner `F : List β → σ`, committed
  deniability at `g` holds iff `F (π.erase T) = g`. This covers hinge SGD, the perceptron and the
  split-counter runs of `ZeroPort.lean` as well (they are deterministic functions of the history).
- `committed_undeniable_iff`: for the guarded learner at the public state `replay(π)`, `T` is
  undeniable iff `Mattered t C π T`, i.e. `replay(π) ≠ replay(π.erase T)`; `Mattered` is
  decidable for finite `α` (instance in the file).
- `mattered_written` (via `run_erase_nonwriter`): a lesson that mattered was written.
  `written_not_mattered` (`t = 2`, `C = 1`, order `{0}, {0, 1}`, by `decide`): the converse fails.

The certificate of committed presence is the replay itself: two runs of `|π|` steps, each step a
guard test and a write on `|T|` ports, so time `O(Σ_{U∈π} |U|)`, linear in the size of the data.
It needs no hint from the trainer, only the committed data and order.

**The theorem pair.**
- `free_order_receipt_free` (`1 ≤ C`): (i) absence is certified by a zero port, soundly and
  completely for the port-only reader (`zero_port_exact`); (ii) presence on the gadget is the
  absence of an exact cover (coNP-hard to certify); (iii) a lived history that writes `T` does not
  certify presence.
- `committed_order_auditable` (`1 ≤ C`, `π` duplicate-free, finite ports): (i) presence is
  exactly `Mattered`; (ii) `Mattered` is decidable; (iii) a lesson that mattered was written;
  (iv) absence is still certified by a zero port.

So receipt-freeness and committed-order auditability exclude each other: the protocol that makes
unlearning auditable by replay (`sgd-forgery/protocol/`) also hands every replayer a receipt of
presence. What separates them is whether the verifier knows the order and the data.

## 3. Positioning

**Bloom filters.** A Bloom filter also answers absence with certainty and presence with doubt,
but the doubt is informational: the filter does not determine the set, and given the whole set,
presence is a lookup. Here presence is a function of the public data `(c, g)`: the curriculum and
the state determine whether `T` is undeniable. The uncertainty is computational (coNP-hardness of
the certificate), not missing information. The absence side is the same in spirit (a zero cell
proves non-insertion; `not_written_of_zero`), with the difference that a guarded learner decides
for itself which insertions happen.

**Receipt-freeness in e-voting.** Benaloh–Tuinstra (STOC 1994) and coercion resistance
(Juels–Catalano–Jakobsson, WPES 2005): the voter must not be able to prove how it voted, even
willingly, while the tally stays verifiable. The analogue here: the trainer cannot prove that a
lesson was necessary, while absence stays verifiable by anyone. Differences: e-voting protocols
get receipt-freeness from randomness the voter cannot open (cryptographic assumptions, untappable
channels); here it comes from the combinatorics of the learner and holds only in the worst case,
only in free order, and only for lessons without a private port. A tag port carried by `T` alone
(`tag_iff`, `OwnerCheck.lean`) is a one-read receipt of writing; and in committed order the replay
is a receipt. The e-voting lesson carries over: verifiability that fixes the order (the bulletin
board) is exactly what creates receipts unless something hides the order.

**Proof-system lower bounds for certificates of necessity.** A presence certificate is a proof
that "the rest of the curriculum lives `g`" is unsatisfiable, the same shape as "this public state
has no lived history", for which the package has unconditional lower bounds on expander-wired keys:
Resolution (`HardHalfSize.lean`, `HardHalfExpansion.lean`), Polynomial Calculus degree
(`lemmaG_degree`, `maj5_pc_hardness_random`), DAG-like Res(⊕) size (`resLin_braun_expanding_lin`,
`resLin_braun_random_lin`, `Statement.lean`; tree-like in `TreeResLin*.lean`), with
`resLin_certifies_no_key` linking refutations to "no lived history". When the residual problem
after removing `T` is such a keyed CSP, these give exponential lower bounds for presence
certificates in those systems. This transfer is on paper: `ReceiptFree.lean` proves the reduction
to exact cover, not a reduction from the keyed CSPs to undeniability. Against general verifiers the
statement is conditional: no short receipt unless NP = coNP (worst case); an average-case version
(random curricula near the hard window) would need an average-case or one-way assumption, as in the
rest of the package (`GoldKey.lean`).

## 4. Scope and limits

- **Absence needs records that never decrease.** Guarded learners and the perceptron on positive
  examples on the weights; hinge SGD and the signed perceptron only on the split counters `(P, N)`
  (`hinge_weight_zero_unsound`: a zero weight proves nothing).
- **Presence hardness is worst case** and is proved on the `t = 1` gadget (X3C). On natural keys
  (`natural/deniability.py`, RESULTS section "Deniable lessons") the share of deniable lived lessons
  goes to 100 % above c* ≈ 3.55: there `T` is deniable and there is no presence to certify. Below
  c*, most lived lessons are undeniable, and whether certifying it is hard on average is not
  measured (Algorithm X finishes at n ≤ 120).
- **Private ports break receipt-freeness**: if a port is carried by `T` alone (and `T` occurs
  once in the curriculum), no history
  without `T` touches it (`run_untouched`), so a nonzero reading there is a one-read receipt of
  presence (`tag_iff`).
- **Committed model**: duplicate-free order (the protocol bans exact duplicates). With repeated
  lessons, different copies of `T` can be removed and `committed_admissible_eq` fails; the
  committed notion is then a disjunction over the copies, still decided by `|π|` replays.
- **Presence vs. writing.** `Mattered` and `Undeniable` both differ from "written"
  (`written_not_mattered`, `lived_writer_deniable`); a receipt of writing (a tag port, the lived
  history) is not a receipt of necessity.
- Discrete guarded model only; nothing here is measured on SGD.
