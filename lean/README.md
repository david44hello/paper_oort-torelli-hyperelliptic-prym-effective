# Arithmetic rigidity of primitive integral symplectic similitudes

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective).

The selected theorem proves arithmetic rigidity for a primitive integral symplectic similitude with positive integral multiplier. If conjugation takes every integral Hamiltonian matrix to an integral matrix, the multiplier is one and the determinant is a unit. The other 26 library results include lattice and index bounds. The global geometric theorems remain outside this formalization.

The [proof guide](WHAT_TO_READ.md) explains the assumptions and the argument.

## How to verify

Install Lean through elan, Python 3, ripgrep and the SHA-256 utilities from
GNU Coreutils. From this directory run

```sh
bash scripts/check.sh
```

The script builds the library and the comparison files, checks the frozen
statements and audits the axioms. The expected last line is

```text
Verified 27 named axiom reports, including all 1 compared declarations.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
