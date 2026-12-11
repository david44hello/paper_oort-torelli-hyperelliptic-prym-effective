# Proof notes for the frozen v0.51 paper

## Unconditional algebraic, arithmetic, and order-theoretic core

This release branch formalizes the unconditional symplectic-lattice, Cartan-stripping, level-3
adjoint rigidity, resultant/isotypic lattice-index, and Hodge-generic optimality engines from the
26-page `v0.51` paper:

- **Symplectic Lie lattice & Cartan involution (`Basic.lean`, `Lattice.lean`, `Basis.lean`, `Cartan.lean`):**
  Proves for every genus `g` that rank-one Hamiltonian matrices `v vᵀ J` span `sp_{2g}(ℤ)` over `ℤ`,
  constructs an integral symmetric-entry basis of rank `g(2g+1)` with basis bracket coefficients in
  `[-2, 2]`, establishes `symplectic_cartan` at `J₀ = -(1/2) J`, and proves `cartan_stripping`
  (vanishing of the adjoint on invariant compact subspaces).
- **Level-3 transvections & rigidity (`Normalizer.lean`, `Rigidity.lean`):**
  Proves square-zero integral symplectic transvections `I + 3 X`, negative-lift non-unipotency,
  transvection integrality extension, primitive positive similitude rigidity (`m = 1`), and exact
  mod-3 symplectic adjoint kernel `{±I}`.
- **Resultant & isotypic lattice index (`Splitting.lean`, `Isotypic.lean`):**
  Constructs complementary scaled integral projectors from a nonzero characteristic-polynomial
  resultant and proves index divisibility by `|Res(f, h)|^n`, `lcm(d_i)^n`, and multi-factor
  cross-resultant LCM powers.
- **Hodge-generic optimality (`Optimal.lean`):**
  Proves Lemma 4.3(4)(a)–(b) in an abstract dimension-strict inclusion poset with closure operator.

## Scope boundary

Global **Theorems 1.1–1.3** (which depend in the paper on **Theorem 2.1**), **Proposition 2.2**
general reductivity/orbit classification, **Proposition 2.3** subgroup descent, Siegel-to-Shimura
model identifications, geometric degree estimates and Hodge-genericity of the Torelli,
hyperelliptic, and Prym loci, full automorphism-group classification, and Cramér endomorphism-order
bounds sit outside this unconditional release branch.
