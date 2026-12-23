# Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/OZRBN.QFZUM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25574035  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25082538  
**Hexagon:** https://hexagonmath.org/2612.01220  

## Overview

This repository accompanies the preprint:

> **Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections**  
> Dave Goel

Based on the pure Shimura Zilber–Pink and height theorems announced in December 2026 by Alpöge and an anonymous collaborator (whose statements are public while proofs await release), we prove explicit computable bounds for special subvarieties and atypical intersections in A_g. Instantiating the formalism on sp_{2g}(Z) via compact-factor centroid stripping, arithmetic rigidity descent to level 3, and non-asymptotic Hodge-integral and Negativity-Lemma degree bounds, we obtain explicit genus-only bounds on the number, complexity, and witnessed endomorphism-suborder discriminants of all maximal special and optimal subvarieties in T_g-bar (g ≥ 4), H_g-bar (g ≥ 3), and P_g-bar (g ≥ 6), on CM discriminants of isolated CM points, and on canonical polarized isotypic splitting degrees at 0-dimensional optimal points and Hodge-generic points of positive-dimensional optimal subvarieties, alongside uniform subpolynomial counts, polynomial splitting bounds for k-parameter families over K containing ζ, and integer-size coordinate height bounds.

## Contents

- `paper/oort_torelli_hyperelliptic_prym_v2.pdf` — Frozen `v2` manuscript PDF (26 pages).
- `paper/oort_torelli_hyperelliptic_prym_v2.tex` — Single-file public LaTeX source for `v2`.
- `lean/` — Lean 4 formalization companion and `lake comparator` challenge (pinned at tag [`v2.01`](https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective/tree/v2.01/lean), Apache License 2.0).
- Earlier release: tag [`v0.51`](https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective/tree/v0.51).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (the primitive integral symplectic-similitude rigidity step of Lemma 3.1 part 2 (showing that a primitive integral matrix with positive multiplier whose conjugation sends every integral Hamiltonian matrix to an integral matrix has multiplier 1, is symplectic, and has unit determinant)) is proved unconditionally using only Lean's three standard axioms. Theorems 1.1–1.3, Theorem 2.1, Propositions 2.2–2.3, the remaining parts of Lemmas 3.1–3.2 and 4.2–4.3, full automorphism classification, geometric degree estimates, and Hodge-genericity of the Torelli, hyperelliptic, and Prym loci are not formalized as stated.

The Lean folder at tag `v2.01` also holds 26 supporting library declarations listed in `lean/CLAIM_MAP.tsv`, separate from this single checked comparison.

## License

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:02:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
