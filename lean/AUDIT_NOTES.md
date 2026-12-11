# Arithmetic scope of the v0.51 paper

Only `Siegel.primitive_similitude` is compared. It starts with a primitive
integral matrix A, a positive integer m with AᵀJA = mJ, and the assumption
that A X (−J Aᵀ J) is entrywise divisible by m for every integral Hamiltonian
matrix X. The [guide](WHAT_TO_READ.md) explains how the rank-one tests force
m = 1, and why det A is a unit.

The paper obtains A by lifting an automorphism and deduces positivity from
the domain it preserves. These steps lie outside the comparison. The separate
modulo-three calculation is in the library. For the integral basis the proof
indexes independent entries of the symmetric matrix −XJ, which changes the
order and signs of the block basis used in the paper.

The [claim map](CLAIM_MAP.tsv) describes the other 26 results. The abstract
optimality argument assumes a closure operator and a strictly increasing
dimension function. It does not establish Hodge-genericity of any geometric
locus. The global Theorems 1.1–1.3 remain outside Lean.
