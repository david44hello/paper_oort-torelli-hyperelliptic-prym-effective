# Symplectic Lie Lattice, Cartan Stripping, Resultant Index & Optimality — Lean 4 Formalization

This Lean 4.35.0 library formalizes **27 unconditional theorems** (zero external hypotheses, zero custom axioms, zero `sorry` in proof modules) from the 26-page `v0.51` paper *Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections*. [Paper archive](https://doi.org/10.5281/zenodo.25082539)

| Printed result | Standalone Comparator targets (`lean/RegistryChallenge.lean`) |
| --- | --- |
| Proposition 2.2(1), Lemma 3.2(1) | `Siegel.cartan_stripping` |
| Lemma 3.1(1), eq. (3.2) | `Siegel.symplectic_cartan` |
| Lemma 3.1(1), eq. (3.1), Lemma 4.2(1) | `Siegel.rank_one_lattice` |
| Lemma 4.2(1) | `Siegel.level_transvections` |
| Lemma 3.1(2) | `Siegel.primitive_similitude`, `Siegel.level_three_kernel` |
| Lemma 3.2(1),(3), eq. (3.8) | `Siegel.resultant_lattice`, `Siegel.isotypic_lattice` |
| Lemma 4.3(4)(a)–(b) | `Siegel.hodge_generic_optimality` |

Eighteen additional unconditional theorems in `Siegel/` prove the integral basis rank `g(2g+1)` and structure-constant bound `≤ 2`, negative-lift non-unipotency, transvection integrality extension, and multi-factor cross-resultant family index divisibility. Global **Theorems 1.1–1.3** (conditional in the paper on **Theorem 2.1**), **Proposition 2.2** general reductivity, **Proposition 2.3** subgroup descent, geometric degree bounds and Hodge-genericity of the Torelli/hyperelliptic/Prym loci, and Cramér endomorphism-order bounds are outside this unconditional release branch and recorded explicitly in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

Run `bash scripts/check.sh` with pinned Lean and Mathlib `v4.35.0` to build and verify all `27` named axiom reports (`PrintAxioms.lean`). Run `lake comparator --config=comparator.json` to compare all `9` standalone headline statements and solutions (`RegistryChallenge.lean`, 111 lines, carries `9` deliberate statement-side `sorry` placeholders; all `11` proof modules under `Siegel.lean`, `Siegel/*`, and `RegistrySolution.lean` have zero `sorry` and zero custom axioms). [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
