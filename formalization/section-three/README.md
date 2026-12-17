# The polynomial proof of Theorem 1.1

[SectionThreeCircuit.lean](SectionThreeCircuit.lean) proves
`ThinMatmul.SectionThree.polynomial_fixed`. Fix 0 ≤ β < 1/2. Lean chooses
a positive saving and two constants before the field and N. For every
field in `Type` and N ≥ 2, one program multiplies an N by N matrix by an
N by ⌊N^β⌋ matrix. It uses at most W N² field operations and
N²(1 + R N^(−saving)) bilinear products. The program includes the
linear maps and the padding.

Run `./section-three/verify.sh` from the parent directory with elan and
Bash installed. It builds the shared library with Lake and compiles
these modules from source in a temporary directory. The final
[check](SectionThree.lean) examines transitive axioms and proof
dependencies. Use `--compiled` only when LEAN_PATH already points at
both compiled projects and their pinned dependencies. The parent
`./verify.sh` checks the two base projects separately.

## Following the paper

All names in the table are relative to `ThinMatmul`.

| Paper | Where to read the proof |
|---|---|
| Lemma 3.1 | [Border.Grow.One.one_bound](SectionThreeSeed.lean) starts with narrow panels and a single root with equally likely targets. [Border.uniform_border_seed_limit](SectionThreeUniform.lean) gives the two vanishing errors and a degree bound common to every field. |
| A basis for each word | [bounded_bases](SectionThreeBasis.lean) perturbs the first matrix, clears the denominators for all bases at once and bounds the degrees. [rare_positions](SectionThreeLetters.lean) bounds the positions outside the most frequent letters. |
| Which forms to save | [boundary_scans](SectionThreeSaved.lean) applies Appendix A to both score tests. [Factors.read_eq](SectionThreeBank.lean) expresses a row at the second factor as a tensor directly on the original entries. |
| Expanding a word | [stopped](SectionThreeStop.lean) stops at a saved row or an entry. [triangular_pair](SectionThreeExpansion.lean) composes the two stopping rules. [expand_row](SectionThreeBranch.lean) charges branching outside the basis. |
| Taking the coefficient | [seed_power](SectionThreePrepared.lean) lifts the seed to all tensor powers. [Expansion.correct](SectionThreeSupport.lean) moves the path multipliers to the vector side. [Expansion.plan_correct](SectionThreePlan.lean) proves the scalar formula. |
| Linear maps | [complete_scan](SectionThreeCompleteScan.lean) connects the encoder, cyclic scans and decoders. [all_tests](SectionThreeTests.lean) counts the calls over every basis and boundary. [Short.compile](SectionThreeCompile.lean) produces the first network. [Expansion.networks](SectionThreeNetwork.lean) attaches the right and output networks. |
| Lemma 3.2 | [polynomial_list](SectionThreePolynomial.lean) chooses the power and proves the numerical estimates. [Short.available](SectionThreeAvailable.lean) packages the networks on one square. [polynomial_lists](SectionThreeCircuit.lean) supplies the list required by the panel argument. |
| Theorem 1.1 | [from_list](SectionThreeWidth.lean) uses the panels of Lemma 2.2. [of_lists](SectionThreeFinal.lean) handles the bounded initial range. [polynomial_fixed](SectionThreeCircuit.lean) instantiates this argument with the polynomial list. |
| Theorem 1.3 | [narrow_border_threshold and narrow_border_square](SectionThreeThreshold.lean) start the existing many-root induction with narrow panels. |

## Proof choices

For Lemma 3.1 we fix the tolerance first and let it tend to zero by
diagonalization. A [compactness argument](SectionThreeDegree.lean) gives
a field-independent degree bound. It descends a finite polynomial
identity from a field quotient of a product of fields.

The perturbation makes the pivots nonzero in the chosen order. Lean
uses fraction-free elimination. It measures distance from the mean
with digits starting at zero. With g = ⌊εd⌋, the stopping threshold is g
and the scans cover the larger set at threshold εd/2. For large d this
includes every stopped row. The proof counts distinct endpoints and
keeps a factor (q+1)² for the boundary numbers. The number q of groups
depends only on η. The [size estimates](SectionThreeBounds.lean) absorb
this factor and the cost of extracting coefficients.

The polynomial circuit proof uses fields in Lean's first universe.
The [integral instantiation](SectionThreeFinal.lean) works in arbitrary
universes. The two share the deduction from a short list. The dependency
check excludes the integral short list and the earlier arithmetic
theorem from the polynomial proof. Theorem 1.3 still uses the existing
schedule in which the root sizes first grow and then shrink.
