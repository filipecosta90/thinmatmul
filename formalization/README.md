# Lean formalization of thin matrix multiplication

[Paper](../main.pdf) · [Proof map](../main.pdf#page=12) · [Lean theorem guide](lean/PROOF-MAP.md)

Start with the [guide to Section 3 and Appendix C](section-three/README.md).

* [Theorem 1.1](section-three/SectionThreeCircuit.lean) uses the polynomial short list from Lemmas 3.1 and 3.2.
* [Theorem 1.3](section-three/SectionThreeThreshold.lean) halves the remaining budget and clips the target proportion using the accumulated grid shift.
* [Theorem 1.4](section-three/SectionThreePoissonFinal.lean) uses continuous Poisson spacings and the count match from Lemma C.3.

The [theorem guide](lean/PROOF-MAP.md) links each step to its proof. The [index](audit/claims.tsv) lists
the base library statements, including independent proofs of these bounds.

The [core project](lean/README.md) uses Lean's standard library.
The [Mathlib project](lean-real/README.md) imports it and proves the
statements over fields with real exponents. Keep the two directories
side by side.

## Checking the proofs

To check the formalization, install elan and use Bash 3.2 or later.
Both projects pin Lean 4.35.0-rc2. From this directory, run

```sh
./verify.sh
./section-three/verify.sh
```

The [second command](section-three/verify.sh) checks these three
proofs and their dependencies. The [first command](verify.sh) builds fresh copies of both projects and runs
the [axiom and dependency checks](audit/README.md). The first run
downloads the pinned dependencies and Mathlib cache. Set
`LEAN_NUM_THREADS` to control parallelism.
