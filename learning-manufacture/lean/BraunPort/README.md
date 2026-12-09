# BraunPort: vendored Lean code of K. Braun

The 30 files in this folder are the import closure of `claims/GenericCNFSubspaceCriterion.lean`
in Kamil Braun's repository <https://github.com/kbr-/math-research> (folder `formalization/claims`,
commit `8904bf09a5376f48a00d1c25d079bf0c6441502a`). They formalise the generic CNF subspace criterion
of K. Braun, *Exponential lower bounds for DAG-like Res(⊕)* (arXiv:2609.23015, a 2026 preprint,
not peer-reviewed), Thm 7.1 = `MathResearch.PolynomialCalculus.generic_CNF_subspace_criterion`.

License: the software of that repository is MIT-licensed (Copyright (c) 2026 Kamil Braun); the
license text is in `LICENSE` in this folder. This repository's code is also MIT, so the files can be
redistributed with that notice.

Changes made here: `import claims.X` became `import BraunPort.X`, a three-line attribution comment was
added at the top of each file, and in `BinaryAffineZeroCover.lean` and `FiniteAffineCoordinates.lean`
the deprecated `AffineMap.linearMap_vsub` was renamed to `AffineMap.linear_apply_vsub` (the build
treats warnings as errors). The declarations live in Braun's namespace `MathResearch`. No statement
or proof was otherwise changed.
