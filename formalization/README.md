# Lean formalization of thin matrix multiplication

[Paper](../main.pdf) · [Proof map](../main.pdf#page=12) · [Lean theorem guide](lean/PROOF-MAP.md)

Start with [Theorem 1.1](lean-real/Theorem11.lean) or browse the
[public statements](lean-real/Paper.lean). The [theorem guide](lean/PROOF-MAP.md)
explains which constructions Lean uses, including places where its proof
differs from the paper. The [index](audit/claims.tsv) lists each LaTeX
label, the Lean declaration under `ThinMatmul`, and its scope.

The [core project](lean/README.md) uses Lean's standard library.
The [Mathlib project](lean-real/README.md) imports it and proves the
statements over fields with real exponents. Keep the two directories
side by side.

## Checking the proofs

To check the formalization, install elan and use Bash 4 or later.
Both projects pin Lean 4.35.0-rc2. From this directory, run

```sh
./verify.sh
```

The [script](verify.sh) builds fresh copies of both projects and runs
the [axiom and dependency checks](audit/README.md). The first run
downloads the pinned dependencies and Mathlib cache. Set
`LEAN_NUM_THREADS` to control parallelism.
