# Section 3 and the border rank proofs in Appendix C

[SectionThreeCircuit.lean](SectionThreeCircuit.lean) proves
`ThinMatmul.SectionThree.polynomial_fixed`. Fix 0 ≤ β < 1/2. Lean chooses
a positive saving and two constants before the field and N. For every
field in `Type` and N ≥ 2, one program multiplies an N by N matrix by an
N by ⌊N^β⌋ matrix. It uses at most W N² field operations and
N²(1 + R N^(−saving)) bilinear products. The program includes the
linear maps and the padding.

The other two starting points are [the threshold](SectionThreeThreshold.lean)
for Theorem 1.3 and [the general rank bound](SectionThreePoissonFinal.lean)
for Theorem 1.4. They use separate probability arguments.

Run `./section-three/verify.sh` from the parent directory with elan and
Bash installed. It builds the shared library with Lake and compiles
these modules from source in a temporary directory. The final
[check](SectionThree.lean) examines transitive axioms and proof
dependencies. Use `--compiled` only when LEAN_PATH already points at
both compiled projects and their pinned dependencies. The parent
`./verify.sh` checks the two base projects separately.

## Following the paper

The first entries start in `ThinMatmul`. The threshold uses `ThinMatmul.Border.Grow` and the clock uses `ThinMatmul.Border.Refresh`.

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
| Theorem 1.3 | [Half.supply](SectionThreeThreshold.lean) builds the list of roots. The same file derives `narrow_border_threshold` and `narrow_border_square`. |
| Lemma C.3 | [Poisson.border_gains](SectionThreePoissonFinal.lean) combines the [occupation bound](SectionThreePoissonOccupy.lean) with the group and prefix estimates. |
| Theorem 1.4 | [Poisson.all_shapes and square_bound](SectionThreePoissonFinal.lean) give the general and square bounds. [Poisson.columns_large and columns_ceil](SectionThreePoissonColumns.lean) handle both roundings. |

## The single root and the polynomial list

For x = 2 log₂ b, [paper_seed](SectionThreeSeed.lean) takes d = ⌈x^(2/3)⌉,
n = ⌊x − 4d⌋ intervals and groups of size ⌈√x⌉ up to the final group.
The width is ⌊2^(x/4 − 2d)⌋ and the term count is ⌊(1 + 384/x)b²⌋.
[The limit proof](SectionThreeUniform.lean) uses these functions directly.

To choose one degree for all fields, [uniform_seed_degree](SectionThreeDegree.lean)
clears the denominators of a rational polynomial formula. The same identity
works in every field where the common denominator remains nonzero. For
each exceptional prime use a formula over its prime field, then take the
maximum of the finitely many degrees. This makes the uniformity step
explicit after interpolation.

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
theorem from the polynomial proof.

## The threshold

Start with [Half.supply](SectionThreeThreshold.lean). It sets
w = ⌊2x − 2d⌋ and keeps a single occupation test across the whole
list. The scale d has order ℓ³. [Steer.square_seed](SectionThreeSteerBounds.lean)
checks that the two starting sides are exactly 2^d even for unequal
target sides. The initial imbalance costs at most 2d bits in the
width estimate, absorbed in the O(ℓ³) allowance.

1. [Half.all_halves](SectionThreeHalfHalving.lean) proves that each root
   takes n = ⌊w/2⌋ intervals and replaces w by w − n until w < d.
2. After s elapsed intervals, [groupLength](SectionThreeGroupRule.lean)
   takes ℓ + ⌈min(s,n)/(Dℓ)⌉ intervals, shortening the last group.
   The first root has O(ℓ²) groups by comparison with a slower growing
   schedule. [later_parts](SectionThreeGroupLater.lean) uses s ≥ n to
   bound the number of groups on each later root by O(ℓ).
   [Budget.prepare](SectionThreeSteerReady.lean) verifies storage at every
   successful prefix.
3. Write V for the current second side and p₂ = 2ρ. The
   [target probability](SectionThreeSteerFlexDef.lean) on every root is

   $$
   \sigma=\max\{\delta,\min\{1-\delta,
     (p_2 x-\log_2 V+\Delta)/w\}\}.
   $$

   The accumulated shift Δ starts at zero. A root with t groups
   [adds t log₂(grid ℓ)](SectionThreeSteerState.lean). The proof
   [bounds the unclipped fraction](SectionThreeSteerFlexControl.lean)
   on surviving histories. Before the random and rounding errors, one
   step multiplies the imbalance log₂ V − Δ − ρ(2x − w) by (w − n)/w.
   [steer_balance](SectionThreeSteerFlex.lean) bounds the resulting error.
4. [Half.half_pay](SectionThreeSteerPay.lean) pays for the first root.
   [Steer.suffix](SectionThreeSteerSuffix.lean) passes its output, shift
   and occupation time to [Steer.induct_large](SectionThreeSteerInduct.lean).
   [Steer.step](SectionThreeSteerStep.lean) maintains the three side
   estimates. [Steer.terminal](SectionThreeSteerFinish.lean) checks the
   width and the room for cropping when the budget runs out.

## Matching counts in Lemma C.3

Names in this section are relative to `ThinMatmul.Border.Refresh.Poisson`.

[vol](SectionThreeSimplex.lean) integrates over the continuous spacings
between ordered points. For m points it integrates the first m gaps,
assigning the remaining time to the last label. Each ordered point
configuration contributes density e^(−T) times the probability of its
label word. [vol_perm](SectionThreeExchange.lean) proves exchangeability
by reversing two integrals over a triangle. For the last pair of gaps
it reflects their common interval.

[split_clock](SectionThreePoissonCounts.lean) identifies the law of the
interval counts conditional on m arrivals with the law of the counts
in m independent labels. The [variance calculation](SectionThreeTypical.lean)
puts at least half the mass in T/2 ≤ m ≤ 2T for T ≥ 100.
[match_mass](SectionThreePoissonMatch.lean) groups the good mass by
two counts and applies Cauchy–Schwarz. The total determines the third count.

Lean uses a sufficient event for the boundary test in the paper.
In each interval of length b = T zᵢ, require the last point or the
interval start to lie within four time units of its end. For a points
the [retained fraction](SectionThreeHit.lean) is 1 for b ≤ 4 and
1 − (1 − 4/b)^a otherwise. [block](SectionThreeBlock.lean) integrates
this portion of the simplex, including the case of zero points.
[ordered_lower](SectionThreeOrdered.lean) groups the spacings by label.
The first two cumulative errors are at most four and eight. The final
gap is at most twelve, so it can go to any initial label. This also
covers zero label probabilities. The sum of the absolute occupation
errors is at most 24.

[renewal](SectionThreeArrivals.lean) splits the integral at the first
arrival in a step. [first_hit](SectionThreeRenewal.lean) sums over
further arrivals in that step. [sampled](SectionThreeCoupling.lean)
compares continuous occupation with the left endpoint of every step.
At most m arrivals and maximum step duration h cost at most mh per
coordinate. [occupation_probability](SectionThreeContinuous.lean)
gives the finite bound

$$
\Pr[\text{all three occupation errors are at most 30}]
\ge \frac{1}{8(2T+1)^2}
$$

when T ≥ 100 and 2Th ≤ 5. [occupy](SectionThreePoissonOccupy.lean)
specializes it to the paper’s dyadic clock. [border_gains](SectionThreePoissonFinal.lean)
combines it with the group and prefix bounds to obtain the joint
probability x^(−20). Both rank statements and the rounded column
corollaries use this gain lemma.
