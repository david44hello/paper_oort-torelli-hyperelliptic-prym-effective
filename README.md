# Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v0.51 (December 10, 2026)  
**Paper:** *Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections* (26 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25082538 (v0.51: https://doi.org/10.5281/zenodo.25082539)  
**Hexagon:** https://hexagonmath.org/2612.01220

## Scope of the Lean 4 Formalization

This branch carries a **100% unconditional** Apache-2.0 Lean 4.35.0 formalization of **27 theorems** across **11 zero-sorry proof modules** (`lean/Siegel.lean`, `9` submodules under `lean/Siegel/`, and `lean/RegistrySolution.lean`; `13` `.lean` files total) from *Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections* (`v0.51`):

- **Nine standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 111 lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, `9` deliberate statement-side `sorry` placeholders):**
  1. **Proposition 2.2(1) & Lemma 3.2(1) (`Siegel.cartan_stripping`):** Cartan eigenspace signs and vanishing of the adjoint on invariant compact subspaces where the Killing form is nonpositive.
  2. **Lemma 3.1(1), eq. (3.2) (`Siegel.symplectic_cartan`):** Standard symplectic base point `J₀ = -(1/2) J`, cubic adjoint, negative-transpose Cartan involution, and positive trace form for every genus.
  3. **Lemma 3.1(1), eq. (3.1) & Lemma 4.2(1) (`Siegel.rank_one_lattice`):** Integral rank-one Hamiltonian matrices `v vᵀ J` span `sp_{2g}(ℤ)` in every genus.
  4. **Lemma 4.2(1) (`Siegel.level_transvections`):** Rank-one generators are square-zero Hamiltonian matrices yielding integral level-3 symplectic transvections `I + 3 X`.
  5. **Lemma 3.1(2) (`Siegel.primitive_similitude`, `Siegel.level_three_kernel`):** Primitive positive integral similitudes preserving `sp_{2g}(ℤ)` have multiplier `1` and unit determinant; the mod-3 symplectic adjoint kernel is `{±I}`.
  6. **Lemma 3.2(1),(3), eq. (3.8) (`Siegel.resultant_lattice`, `Siegel.isotypic_lattice`):** Complementary scaled integral projectors and kernel-lattice index divisibility by `|Res(f, h)|^n` and `lcm(d_i)^n`.
  7. **Lemma 4.3(4)(a)–(b) (`Siegel.hodge_generic_optimality`):** Maximal closed special loci have defect `0` and are optimal; atypical loci in a Hodge-generic ambient locus admit proper optimal covers of no larger defect.
- **Eighteen supporting unconditional theorems (`lean/Siegel/`):** prove the symmetric-entry integral basis rank `g(2g+1)` and basis bracket coefficient bound `≤ 2` (`integral_rank`, `bounded_bracket_expansion`), negative-lift non-unipotency (`negative_lift_not_unipotent`), transvection integrality extension (`integrality_by_transvections`), arbitrary-factor cross-resultant family index divisibility (`resultant_family_index`), and symplectic algebra identities.

All `11` proof modules (`Siegel.lean`, `Siegel/*`, `RegistrySolution.lean`) build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing `9` deliberate `sorry` placeholders.

**Not formalized in Lean:** Global **Theorems 1.1–1.3** (conditional in the paper on **Theorem 2.1**), **Proposition 2.2** general reductivity and orbit classification, **Proposition 2.3** subgroup descent, Siegel-to-Shimura model identifications, geometric degree bounds and Hodge-genericity of the actual Torelli, hyperelliptic, and Prym loci, full automorphism-group classification, and Cramér endomorphism-order bounds.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Siegel/`, `9` submodules + `Siegel.lean`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification scripts (`scripts/check.sh`, `scripts/kernel_replay.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
