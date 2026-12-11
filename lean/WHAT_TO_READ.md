# How to read the arithmetic rigidity theorem

Start with `Siegel.primitive_similitude` in [Rigidity.lean](Siegel/Rigidity.lean).
This is the only theorem selected for comparison. It formalizes the matrix
argument in the proof of Lemma 3.1(2) of the [paper](https://doi.org/10.5281/zenodo.25082539).

## Which matrices does the theorem cover?

Let J be the standard alternating matrix with block rows (0,I) and (−I,0)
in dimension 2g. Take an integral matrix A of that size and a positive
integer m satisfying AᵀJA = mJ. Assume that no prime divides all entries of A.

A matrix X is Hamiltonian if XᵀJ + JX = 0. For every integral Hamiltonian
matrix X assume that there is an integral matrix Y with

    A X (−J Aᵀ J) = m Y.

Since (−J Aᵀ J) A = mI, this says that conjugation by A sends X to an
integral matrix. Lean uses the displayed equality to work entirely over
the integers. It concludes that **m = 1**, AᵀJA = J and det A is a unit
in ℤ. The theorem does not assume that conjugation is onto the lattice.

## Why does primitivity matter?

Test the hypothesis on X = vvᵀJ, taking v to be each coordinate vector.
Multiplying the resulting equality by −J gives a matrix whose diagonal
entries are the squares of the entries in one column of A. Thus m divides
every squared entry. Any prime dividing m would divide every entry of A,
contrary to primitivity. Positivity gives m = 1, and the displayed left
inverse identity gives a unit determinant.

For example, in positive genus A = 2I has multiplier 4 and conjugation fixes
every matrix. It fails precisely the primitivity condition.

## The other 26 library results

- `Basic`, `Lattice`, `Basis` and `Cartan` treat rank-one generators, an
  integral basis, bracket bounds and signs of quadratic forms.
- `Normalizer` and `Rigidity` also treat level-three transvections and the
  kernel of the symplectic adjoint action modulo three.
- `Splitting` and `Isotypic` bound lattice indices using resultants or
  denominators for rational maps.
- `Optimal` works in a partially ordered set with a strictly increasing
  dimension function and a closure operator.

See the [claim map](CLAIM_MAP.tsv) for all 27 results. The matrix theorem
starts after the paper has obtained a primitive integral lift and a positive
multiplier. Full automorphism classification, geometric degree estimates,
Hodge-genericity of the named loci and Theorems 1.1–1.3 remain outside Lean.

## Verification

Run `bash scripts/check.sh` in the Lean project to check the frozen hashes,
build the code and audit the 27 named axiom reports. With Comparator installed,
run `lake comparator --config=comparator.json` for the selected statement.
The proof files use only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. The single placeholder in `RegistryChallenge.lean`
marks the statement for comparison.

The library and standalone solution match the cold build at `e884bc94`.
The updated command passed with zero errors and some warnings. The new
comparison selects only `Siegel.primitive_similitude`.
Comparator accepted the selected result in standard, external NanoDa 0.4.32 and
paranoid modes.

The library replay produced 24,160 export records. All seven export checker
runs passed. The script `bash scripts/kernel_replay.sh` runs Lean in default
and paranoid modes, lean4lean, bundled NanoDa, con-leche and con-ron.
Standalone NanoDa 0.4.32 checked the same export separately. The two NanoDa
runs use the same implementation. Both reported a diagnostic while printing
axioms and no typechecking errors.
