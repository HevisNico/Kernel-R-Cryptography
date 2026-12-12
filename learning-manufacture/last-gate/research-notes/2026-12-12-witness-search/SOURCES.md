# Source map and verification boundaries

The comparison baseline is [main at 64e7f2b](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/64e7f2bb84b50684bb14f01a73b940dff6add9b5), after [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59). See the [increment table](README.md) for overlap. This collection adds research notes and reproducible evidence without extending the scope of any audited Lean module.

## Editorial scope

- The English dossier supplies the nine notes and the manuscripts for increments 24–32. The notes synthesize seven French papers. The [additional proof details](notes/proof-details.md) expand selected arguments in English. The paper names below are source identifiers, not paths in this checkout. The English synthesis does not reproduce every paragraph of the French originals.
- [What row order costs a binary inverter](swap-price.md) is the English treatment of the separate swap manuscript. It retains all nine sections, the 31 displayed formulas and the equation numbering used by [One fixed bit](one-fixed-bit.md).
- [Checking the last implication](last-implication.md) presents the content of the eight-page audit in English Markdown, organized by the original pages. Its reported sample averages are distinguished from the independent geometric calculation. [Choosing the initial letters](choosing-initial-letters.md) extends the audit with a host-dependent schedule and a local deduction lower bound.
- The two later research notes have their executable appendices in [checks](checks/README.md). Historical increment manuscripts have local links, normalized formatting and updated reproduction pointers. The raw archives, duplicate French copies, PDF container and packaging logs are omitted. No claim of priority or transfer of authorship is intended.

## Dossier references

| English material | Source sections |
|---|---|
| 01 · Calibration | Increments 25 §§1–4, 6, 26 §§1–4, 6, 27 §§1–3 and 28 §§1–3. Search gap §§10–11 and oracle elimination §6. |
| 02 · Immunity and transport | Increments 29–31. Kernel-R-transport-et-bit-efface.md §§1–6. The English synthesis includes the fiber, support and acyclic extension deductions. |
| 03 · Restricted circuits | Kernel-R-RO-et-partage.md §§1–10, increment 32, Kernel-R-elimination-par-blocs(1).md §§1–10 and completion §8. |
| 04 · Completion | Kernel-R-seuil-4-et-completion(1).md §§1–7, equations (1)–(12), including the robust count, private regions and masked control. |
| 05 · Search | Kernel-R-ecart-de-recherche(1).md §§1–7, 13–14. The simultaneous-witness requirement is essential for the replacement decoder. |
| 06 · Order | The same search-gap paper §§8–12 and 15, with the Gram calculation, the conditioned measure comparison and the indexed decision control. |
| 07 · Oracle elimination | Kernel-R-eliminer-le-decideur(1).md §§1–7 and the complete program from §8. |
| 08 · Prefix observations | Kernel-R-choix-du-prefixe(1).md §§1–7 and the complete program from §8. |
| 09 · Status | Cross-paper synthesis and a short-description time–space proposal. The proposal is open. |

The French titles appear only to identify provenance. The source papers distinguish random regular hosts, augmented or structured cores, and dense iid hosts. Their guarantees do not transfer between these ensembles without a separate argument.

## Companion programs and controls

All 44 entries in the dossier checksum manifest matched before preparation. The nested increment 24 bundle supplies three imported programs (20, 21, 23), two input fixtures (21, 22), the symbolic checker and its result. The increment 20 program is also present in the separate [rank-two proposal](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57). It is included as a direct dependency so the runner works on the stated baseline without fetching another branch. No earlier manuscript from that proposal is duplicated here.

The original increment 24–30 programs regenerated all seven stored results. The embedded oracle, rounded-observation and swap programs were rerun before translating their comments and output labels. The checkout versions were then run with the rest of the [suite](checks/README.md).

Five companion files mentioned in the French sources were absent from the archive. The table distinguishes the checks reconstructed here from other tests described by the authors. Only the reconstructions in the middle column were run for these five papers.

| Unavailable original | Independent coverage in this collection | Other source-reported examples outside these runs |
|---|---|---|
| check_core.py | Three-letter fiber ranks modulo 2, 3, 5 and 7. The $A_5$ ranks are 178 throughout. For $S_3$ they are 15, 16, 16 and 16. | Triplet deletion, closure over small hosts and a pivot test on paired letters. |
| check_ro.py | Exact centered $A_5$ mixed-swap norm by a group-algebra identity. | Four-dimensional Gram matrices, three-leaf trees, partitions and dispersed rereads. |
| check_kernel_r_blocks.py | Twenty-seven Walsh/inclusion-exclusion comparisons and the exact numerical chain cutoff. | Collision witnesses, three-use selection, the Eulerian obstruction and the quadratic-sign examples. |
| check_kernel_r_completion.py | All $60^3$ masked-comparison triples, including both mask values for every fixed symbol. | Unicyclic graphs, auxiliary-neighbor deficits, marked ports, adaptive proof covers and exact chunk budgets. |
| check_kernel_r_gap.py | All word/order pairs on $A_5^3$ and $S_3^4$ and fresh two-base reconstruction tests over $A_5$ and $C_{60}$. | Reservoir generation, the 255-subset moment test, four-order detection and exhaustive balanced-bit targets. The original two-base draws reported seven ambiguous cases. The new draws yield eight. |

The audit PDF also described a program without supplying its source. Its [independent implementation](checks/check_initial_letters.py) uses a fresh matrix, words and random stream. The original simulation averages remain historical. The new tests cover algebraic identities and finite controls. All host-wide, asymptotic and complexity-theoretic conclusions are paper arguments for review.

## Input fingerprints

SHA-256 hashes identify the source versions before extraction or editing.

| Source | SHA-256 |
|---|---|
| Kernel-R-English-Research-Dossier(1).zip | 02719ab2d2a5455de1ef6a8711c173c95b5a513fb5601a266a6ab29a1a2fe2e5 |
| Kernel-R-increment-24-reproducible.zip | e6418693438f226c8696a764c4bc9058e98e9c564ad83a41bd5b43ea020d0910 |
| Kernel-R-prix-des-echanges(2).md | 050271277cd7f0a7001ff2525e873d592833f4fbec3d2be103165c23abf7bdad |
| Kernel-R-Checking-the-Last-Implication(1).pdf | 42438111c092c48e5e89f4ce079d20865409095bfc89d8f369f84a25d5bfbd1f |
