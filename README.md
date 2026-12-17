# Thin Matrix Multiplication in O(N²) Time

Przemysław Uznański

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Proof map](main.pdf#page=12) · [Lean formalization](formalization/README.md)

How many vectors can we multiply by the same $N \times N$ matrix in
quadratic time? Over every field, for every fixed $0 \leq \beta < 1/2$,
one circuit handles $N^\beta$ vectors in $O(N^2)$ field operations.
It uses at most $(1+o(1))N^2$ bilinear products. At the threshold
$\beta = 1/2$, the paper proves a border rank bound of $(2+o(1))N^2$.

## Reproducing the results

To typeset the paper, run `tectonic main.tex` or `latexmk -pdf main.tex`
in the repository root. The bibliography is included in the source.

The [Lean guide](formalization/README.md) links each result to its
proof and explains the [verification checks](formalization/audit/README.md).
With elan and Bash 4 or later installed, run the following from the
repository root.

```sh
./formalization/verify.sh
```
