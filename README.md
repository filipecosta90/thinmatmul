# Thin Matrix Multiplication in O(N²) Time

Przemysław Uznański · Pathway · 16 December 2026

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Proof map](main.pdf#page=12) · [Lean formalization](formalization/README.md)

Applying an $N \times N$ matrix to one vector takes $O(N^2)$ field
operations. **The same bound holds for $N^{0.49}$ vectors at once, over
every field.**

More generally, let $X$ be an $N \times N$ matrix and let $Y$ have $N$
rows and $N^\beta$ columns. For every fixed $0 \leq \beta < 1/2$,
[Theorem 1.1](main.pdf#page=3) gives one circuit that computes $XY$ with

- $O(N^2)$ field operations in total, including additions and scalar multiplications
- at most $N^2 + O(N^{2-\lambda})$ bilinear products, for some $\lambda > 0$

The constants and $\lambda$ can depend on $\beta$ and are uniform over
fields. Even a [single column](formalization/lean-real/RankLower.lean)
requires $N^2$ bilinear products, so the leading constant is optimal.

## How the circuit shares work

Suppose we need $Ax$, $By$ and $(A+B)z$. Compute $A[x\ z]$ and
$B[y\ z]$, then add their second columns to recover $(A+B)z$.
We now have four matrix-vector products, but only two distinct matrices.

The proof uses this tradeoff on blocks of $X$. It groups vectors that
use the same block into a narrow matrix called a *panel*.
[Lemma 2.2](main.pdf#page=5) lets us process a whole panel at the
asymptotic cost of one vector. [Section 3](main.pdf#page=6) shows how to
keep the number of distinct blocks small enough for the total work to
stay quadratic.

**Floating-point evaluation.** The operation counts assume exact arithmetic.
In [Example 2.1](main.pdf#page=5), multiply the identity $I_2$ by the two
columns $(1,1)^\top$ and $(1,2^{24})^\top$. The first block row has $A=1$
and $B=0$. In IEEE 754 binary32 with round-to-nearest, ties-to-even,
the shared product $1\cdot(1+2^{24})$ rounds to $2^{24}$. Subtracting
the correction $2^{24}$ then gives $0$ instead of $1$ in the top-left entry.

## What changes at the threshold?

At $\sqrt N$ columns the paper gives $N^{2+o(1)}$ field operations and
a **border rank bound of $(2+o(1))N^2$**. Border rank counts terms in a
polynomial formula before extracting the coefficient that gives the
matrix product. That extraction can increase the work, so the border
rank bound alone does not give a quadratic-time algorithm.
[Section 4](main.pdf#page=8) explains the factor of two and why the
quadratic algorithm starts with a slightly narrower product.

## Results and Lean statements

Write $h=(\log\log N)/\log N$. The bound in Corollary 1.2 is uniform
for $\beta$ in any bounded interval starting at $1/2$.

| Result | Guarantee | Lean statement |
| --- | --- | --- |
| [Theorem 1.1](main.pdf#page=3) | Quadratic work for fixed $0 \leq \beta < 1/2$ | [fixed_width](formalization/lean-real/Theorem11.lean) |
| [Corollary 1.2](main.pdf#page=4) | $N^{1+\beta+1/(4\beta)+O(h^{2/5})}$ field operations for $\beta \geq 1/2$ | [Aspect.above](formalization/lean-real/ColumnRange.lean) |
| [Theorem 1.3](main.pdf#page=4) | Border rank at most $(2+o(1))N^2$ at the threshold | [Border.Grow.border_threshold](formalization/lean-real/GrowResult.lean) |
| [Theorem 1.4](main.pdf#page=4) | Border rank for all shapes, including $N^{9/4}2^{O((\log\log N)^2)}$ for square matrices | [Border.all_shapes](formalization/lean-real/BorderComplete.lean) |

For each choice of dimensions, [one circuit](formalization/lean-real/GapUniversal.lean)
works over every ring, including noncommutative rings.
[Section 5](main.pdf#page=9) also gives a deterministic Word RAM algorithm
over presented finite fields of size $Q \leq N^C$ for fixed $C$.
For fixed $0 \leq \beta < 1/2$ it takes $O(N^2\log Q/\log N)$ time,
including preprocessing. This is [optimal](formalization/lean-real/InputOptimal.lean)
up to a constant factor for reading the packed input.

## Reproducing the results

To typeset the paper, run `tectonic main.tex` or `latexmk -pdf main.tex`
in the repository root. The bibliography is included in the source.

The [Lean formalization](formalization/README.md) includes two proofs
of Theorem 1.1. One uses a [two-block split](formalization/lean-real/Theorem11.lean).
The other uses the [integer construction](formalization/lean-real/LinearConstruction.lean)
of [Appendix F](main.pdf#page=33). The [theorem guide](formalization/lean/PROOF-MAP.md)
compares these with the polynomial proof in Section 3.

To build both Lean projects and run the [axiom and dependency checks](formalization/audit/README.md),
install elan and use Bash 4 or later. From the repository root, run

```sh
./formalization/verify.sh
```

## Citation

```bibtex
@misc{uznanski2026thin,
  author = {Uzna{\'n}ski, Przemys{\l}aw},
  title  = {Thin Matrix Multiplication in {$O(N^2)$} Time},
  year   = {2026},
  note   = {Preprint, 16 December 2026},
  url    = {https://github.com/izulin/thinmatmul}
}
```
