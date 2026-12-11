# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v0.51`
manuscript (*Effective Quantitative Oort–Torelli, Hyperelliptic, and Prym Unlikely Intersections*,
Dave Goel, December 10, 2026, 26 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `9` declarations in `comparator.json` belong to namespace `Siegel`, are **100% unconditional**
(zero external hypotheses), are checked with exact definition matching (`"definition_names": []`),
and depend strictly on Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **`Siegel.cartan_stripping`** (**Proposition 2.2(1), Lemma 3.2(1)**): from `A^3 = -A` and
   positive definiteness of `-(K * (1 + 2 • A^2))`, proves `K.det ≠ 0`, involution `(1 + 2 A^2)^2 = 1`,
   eigenspace signs, and vanishing of `A` on any `A`-invariant subspace where `K` is nonpositive.
2. **`Siegel.symplectic_cartan`** (**Lemma 3.1(1), eq. (3.2)**): for every genus `g`, proves
   `J₀ = -(1/2) J` is Hamiltonian, `J₀^2 = -(1/4) I`, cubic adjoint, Cartan involution `-Xᵀ`, and
   strict positivity of the trace pairing on nonzero Hamiltonian matrices.
3. **`Siegel.rank_one_lattice`** (**Lemma 3.1(1), eq. (3.1), Lemma 4.2(1)**): for every genus `g`,
   proves integral rank-one generators `v vᵀ J` span `sp_{2g}(ℤ)` over `ℤ`.
4. **`Siegel.level_transvections`** (**Lemma 4.2(1)**): proves every rank-one generator `X` is
   Hamiltonian with `X^2 = 0` and `T = I + 3 X` is a unipotent integral symplectic transvection.
5. **`Siegel.primitive_similitude`** & **`Siegel.level_three_kernel`** (**Lemma 3.1(2)**): proves
   any primitive positive integral similitude preserving `sp_{2g}(ℤ)` has multiplier `1` and unit
   determinant, and the mod-3 symplectic adjoint kernel is `{±I}`.
6. **`Siegel.resultant_lattice`** & **`Siegel.isotypic_lattice`** (**Lemma 3.2(1),(3), eq. (3.8)**):
   constructs complementary scaled integral projectors from a nonzero polynomial resultant and
   bounds kernel/isotypic lattice indices by `|Res(f, h)|^n` and `lcm(d_i)^n`.
7. **`Siegel.hodge_generic_optimality`** (**Lemma 4.3(4)(a)–(b)**): in any dimension-strict
   inclusion poset with closure operator `C` (`C v = ⊤`), proves maximal closed special loci are
   optimal of defect `0` and atypical loci admit proper optimal covers of no larger defect.

## 2. Supporting Unconditional Modules (`Siegel/`, `18` Additional Audited Theorems)

All `11` zero-sorry proof modules (`Siegel.lean`, `9` `Siegel/*` submodules, `RegistrySolution.lean`,
`13` `.lean` files total, `27/27` public theorems) build strictly on `[propext, Classical.choice, Quot.sound]`:
- `Basic.lean`, `Lattice.lean`, `Basis.lean` (`integral_rank`, `structure_constant_bound`,
  `bounded_bracket_expansion`), `Cartan.lean`, `Normalizer.lean` (`negative_lift_not_unipotent`,
  `integrality_by_transvections`), `Rigidity.lean`, `Splitting.lean`, `Isotypic.lean`
  (`resultant_family_index`), and `Optimal.lean`.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`: global **Theorems 1.1–1.3** (conditional in the paper on
**Theorem 2.1**), **Proposition 2.2** general reductivity, **Proposition 2.3** subgroup descent,
Siegel-to-Shimura model identifications, geometric degree estimates and Hodge-genericity of the
Torelli/hyperelliptic/Prym loci, full automorphism-group classification, and Cramér
endomorphism-order bounds.

## 4. Verification

Run `bash scripts/check.sh` to verify frozen statement hashes, zero forbidden keywords, full build,
and all `27` named axiom reports in `PrintAxioms.lean`. Run `bash scripts/kernel_replay.sh` for
six-checker kernel export replay, and `lake comparator --config=comparator.json` for standalone
statement comparison of all `9` headline targets.
