# Correspondence with the thin matrix multiplication paper

The [proof map on page 12](../../main.pdf#page=12)
shows the dependencies in [the paper](../../main.tex).
All project declarations below belong to the `ThinMatmul` namespace.
The manuscript rounds integer parameters up by default. It rounds panel
widths and the thin dimension in fixed-gap bounds down. Its error terms
use binary logarithms, with $\log s=1$ for $0\le s<2$.
The finite Lean bounds often use $\log_2(2+s)$ for the same purpose.

## The two regimes in the paper

On [page 6](../../main.pdf#page=6)
the paper states Lemmas 3.1 and 3.2, deduces Theorem 1.1 and then
constructs the short list.
[Appendix A](../../main.pdf#page=12) supplies the panel and scan bounds. The split in B
feeds two constructions in C. [Section 4](../../main.pdf#page=8)
explains why the quadratic algorithm uses the narrower formula of
Lemma 3.1. In a tensor power of order $d$, two terms per entry would
become $2^d$ terms per entry.

* **Lemma 3.1 and Theorem 1.3.** Both use the [gains on one root](../../main.pdf#page=20)
  and the [area estimate (12)](../../main.pdf#page=21). Lemma 3.1
  takes a single root with equally likely targets and leaves
  $O((\log b)^{2/3})$ bits of slack on each side. For Theorem 1.3
  the paper [adjusts the targets between roots](../../main.pdf#page=22).
  The [width estimate (13)](../../main.pdf#page=23), symmetry conditional
  on the cuts and the Littlewood–Offord inequality give the factor two.
* **Theorem 1.4.** C.3 controls all three gains simultaneously.
  Only this argument uses a Poisson process.

Both constructions use the [copy count (11)](../../main.pdf#page=19).
It treats interpolation as a step with bundle size $P_t$ and factor
$1/P_t$. Dividing by the cumulative copy count $\mathcal I_t$ bounds
the rounding loss by $P_t/\mathcal I_{t-1}$ per entering state.
For Lemma 3.1 and Theorem 1.3 the group factors cancel the extra
area in (12). For Theorem 1.4 the initial copies make the rounding
loss smaller than the probability of success on all roots.

**Below 1/2.** Section 3 groups vectors with the same first form
from Lemma 3.2 into the panels of Lemma 2.2. Lemma 3.2 takes one
tensor power of the polynomial formula from Lemma 3.1. A
[Vandermonde perturbation](../../main.pdf#page=7) lets each word
choose its most frequent letters as a basis. Two triangular maps
per basis and the polynomial version of Lemma A.1 give the short
list before coefficient extraction over the original field.

The [polynomial proof](../section-three/README.md) follows this argument.
The final [dependency audit](../section-three/SectionThree.lean) checks the
proof terms down to the narrow panels, scans and register networks.
Run `./section-three/verify.sh` from the formalization directory to check it.

| Paper | Lean construction |
|---|---|
| Lemma 3.1 | [Border.uniform_border_seed_limit](../section-three/SectionThreeUniform.lean) uses [one root](../section-three/SectionThreeSeed.lean) and a [field-independent degree bound](../section-three/SectionThreeDegree.lean). |
| Lemma 3.2 | [SectionThree.polynomial_lists](../section-three/SectionThreeCircuit.lean) combines the [expansion](../section-three/SectionThreeSupport.lean), [shared scans](../section-three/SectionThreeCompleteScan.lean) and [two vector networks](../section-three/SectionThreeNetwork.lean). |
| Theorem 1.1 | [SectionThree.polynomial_fixed](../section-three/SectionThreeCircuit.lean) groups the resulting short list into panels. Both bounds hold for the same program. |
| Theorem 1.3 | [Border.Grow.narrow_border_threshold and narrow_border_square](../section-three/SectionThreeThreshold.lean) use [repeated halving](../section-three/SectionThreeHalfHalving.lean) from the first root. |
| Theorem 1.4 | [Border.Refresh.Poisson.all_shapes and square_bound](../section-three/SectionThreePoissonFinal.lean) use [matching counts](../section-three/SectionThreePoissonMatch.lean) in Lemma C.3. |

The [guide to these proofs](../section-three/README.md) lists the
finite parameter choices and where they differ from the paper.

The original [Border.border_seed](../lean-real/SeedAlmost.lean) derives
a seed from an independent arithmetic proof. The polynomial proof
above starts from narrow panels. [OneGrid.finite_list](../lean-real/OneGridFinal.lean)
also supplies the list by placing the integral construction on one square.

**At and above 1/2.** [Corollary 1.2](../lean-real/ColumnRange.lean) specializes Theorem G.1 to
(a,b,c) = (1,1,β). For any fixed B ≥ 1/2, take C = max(1,B) in
[Aspect.fixed_shapes](../lean-real/StraightFinal.lean). The same C works
for every 1/2 ≤ β ≤ B once log₂ N ≥ 2C + 2.

**Dependence on the gap.** [Appendix D](../../main.pdf#page=26) states Theorems D.1
and D.2 for unequal sides. Lemma D.3 supplies the integral short list.
[Lemma D.4](../../main.pdf#page=27) uses this list three times to recover
the width. [Choosing the scale](../../main.pdf#page=28) then proves both theorems.

To construct the list, [Appendix E](../../main.pdf#page=28) balances gains in E.1–E.2
and packs independent products in E.3–E.4. [Appendix F](../../main.pdf#page=33)
builds the graded circuit in F.1–F.2, then
[restates and proves D.3](../../main.pdf#page=37). [Appendix G](../../main.pdf#page=38) reuses the
packing for fixed shapes. Both constructions use the Fourier
transforms of [Appendix I](../../main.pdf#page=42). [Appendix H](../../main.pdf#page=40) combines the
integer identities in Theorem 5.3 and derives the Word RAM bounds.

## Other Lean proofs of Theorem 1.1

[fixed_width](../lean-real/Theorem11.lean)
takes just the two inequalities 0 ≤ β and β < 1/2. Given a field and
N ≥ 2 it produces one arithmetic program, proves its output equals
the Mathlib matrix product with ⌊N^β⌋ columns and bounds both costs.
The constants and the positive saving are independent of the field.
[BudgetTransfer.three_run_fixed](../lean-real/LinearConstruction.lean)
proves the same bounds using D.3 with equal sides. The
[dependency audit](../lean-real/ProofAudit.lean) checks the two proofs
separately.

The first proof follows the finite formula companion
with mirrored histories. Its Lemmas 1 and 2 concern the finite formula
and marked rows. The companion also gives a separate construction
using a transpose to equalize the two sides.
[RealScores.finite_formula](../lean-real/ThinMatmulReal.lean) supplies
the reciprocal tolerances $1/h$ for integers $h>2$ used by
[FixedExponent](ThinMatmul/FixedExponent.lean).

```text
two columns → narrow panels and shared scans ─────────────────┐
                                                            │
splits → batches → mirrored histories → graded first map     │
                          ↓                  ↓              │
                   dimensions       cutoff and expansion    │
                          └──────→ descent and copies        │
                                         ↓                  ↓
                                    finite formula → tensor powers
                                                            ↓
                                      padding and cropping → Theorem 1.1
```

The [core](README.md) uses Lean's standard library. The
[Mathlib project](../lean-real/README.md) supplies real logarithms and
exponentials, compares powers and handles floors. The core uses the
mirrored schedule with three ordinary groups and one exchange label.

**Abstract and general shapes.** [Shape.omega_through_threshold](../lean-real/Shape.lean)
proves ω(a,b,β) = a+b for the piecewise expression when a,b > 0
and 0 ≤ β ≤ ab/(a+b). This includes a single column and equality
at the threshold, in either order of the long sides. `normalized_work`
rewrites the normalized area times any power of N using this exponent.
Identifying the expression with the optimal rectangular exponent
relies on the external results cited in [Appendix C](../../main.pdf#page=25).

## Border rank and the separate transition note

Theorems 1.3 and 1.4 count terms before extracting a coefficient.
[Page 9](../../main.pdf#page=9) relates the number of terms to the
fraction of the first input area retained by the width test.
For Lemma C.1, [Border.Series.interval](../lean-real/BorderSchedule.lean)
handles the integer intervals and [Border.March.pass](../lean-real/BorderPass.lean)
iterates the restrictions.

**Theorem 1.3.** [Grow.narrow_border_threshold](../section-three/SectionThreeThreshold.lean)
bounds the border rank by $(2+C\log_2^3(2+y)/\sqrt{y})N^2$, where
$y=\log_2 N$ and $N\ge 2$. The paper calls this logarithm $x$.
Choose a closed interval inside $(0,2)$ before choosing $C$. The
bound then holds over every field for every $p_1$ in the interval
and $p_2=2-p_1$, rounding all three dimensions up.
[Grow.error_tendsto](../lean-real/GrowSharpCost.lean) proves that the
extra coefficient vanishes. The shift by two in the logarithm handles
bounded $y$ and gives the paper's $O(y^{-1/2}\log^3 y)$.
[Grow.narrow_border_square](../section-three/SectionThreeThreshold.lean) covers integer $N$
and every width through $\lceil\sqrt N\rceil$. This includes either
rounding of $N^\beta$ for $0\le\beta\le 1/2$.
[Grow.border_floor_bound](../lean-real/Paper.lean) states the floor
version explicitly.

**One schedule for a range of widths.** The [threshold proof](../section-three/SectionThreeThreshold.lean)
uses the case $x=y$ of the following bound. The [base library](../lean-real/GrowResult.lean)
also proves it for a range of $y$ with a different schedule.
Lean uses $x$ to control
precision and puts $\ell=\lceil\log_2(2+x)\rceil$. Ordinarily $x=y$.
Fix $0<\delta\le1/4$. [Grow.supply](../lean-real/GrowBase.lean)
chooses a constant $H\ge1$. For every sufficiently large $x$ and
every $1024\le y\le x$ with $\log_2 x\le\delta y$ and $H\ell^3\le y$,
the [statement](../lean-real/GrowTopDef.lean) gives one list of root
lengths **before** the width test, the aspect ratio and the field
are chosen. The targets within each root may depend on the entering
shape and on the width test.

Let $\rho=p_2/2\in[2\delta,1-2\delta]$ and $\kappa=2\rho(1-\rho)$.
The three log dimensions before rounding are $2(1-\rho)y$, $2\rho y$
and $\kappa y+U$. Let $S$ be the sum of the root lengths and $T_*$ the
total time spent off output $X$. For $1\le q\le 2$ and $1/x\le b\le 1/6$,
the two inequalities

$$
\Pr[T_*\ge S/2+B]\ \ge\ 1/q-b+42\ell/x,
\qquad H\ell^3+U\ \le\ \kappa B
$$

suffice for at most $(q+64b)N^2$ terms. Here $q$ controls the leading
coefficient. The manuscript uses the letter $q$ for its group count.

For the threshold, the proof of the bound at $x=y$ proceeds as follows.

1. **One root, Lemma C.2.** A root starts with output $X$. In
   [Root.Pass](../lean-real/TossRoot.lean) let $T$ be this root's time
   off $X$ and $e=G_Z-\sigma n$. The joint event includes $G_Y+G_Z=n$,
   $|e|+|T-n/2|\le C\sqrt{n\ell}$ and
   $|G_X+(2\sigma-1)e-2\sigma(1-\sigma)T|\le C\ell$.
   It bounds all three gains from below on every prefix of pairs.
   Jobs are stored in reverse order.
   [Root.failure](../lean-real/TossRootTiny.lean) bounds the failure
   probability by $x^{-5}$ for $x\ge 2$, $n\le x$ and
   $\delta\le\sigma\le1-\delta$. The mesh level for positive $n$ is
   $\lceil\log_2 n\rceil$. [Root.exact_reward](../lean-real/TossRootExact.lean)
   fixes the targets after a reward $f$ with values in $[0,1]$ is
   specified. The expectation of $f(T)$ times the pass indicator is
   at least the unrestricted expectation minus $x^{-5}$.
   [Steer.induct_large](../section-three/SectionThreeSteerInduct.lean)
   uses this reward for all roots after the first.

2. **Lengths and proportions.** [Half.supply](../section-three/SectionThreeThreshold.lean)
   starts with [square panels](../section-three/SectionThreeSteerBounds.lean)
   of side $2^d$, $d=\lceil D\ell^3\rceil$ and
   $w=\lfloor 2x-2d\rfloor$. [Half.all_halves](../section-three/SectionThreeHalfHalving.lean)
   proves that every root takes $n=\lfloor w/2\rfloor$ until $w<d$.
   The [group rule](../section-three/SectionThreeGroupRule.lean)
   uses $J=\ell+\lceil\min(s,n)/(D\ell)\rceil$ after $s$ intervals,
   shortening the final group. [Half.half_pay](../section-three/SectionThreeSteerPay.lean)
   covers the $O(\ell^2)$ groups on the first root. [Half.later_parts](../section-three/SectionThreeGroupLater.lean)
   bounds the number on each later root by $O(\ell)$.

   On every root [Flex.choose](../section-three/SectionThreeSteerFlexDef.lean)
   clips $(2\rho x-\log_2 V+\Delta)/w$ to $[\delta,1-\delta]$.
   [Steer.shift](../section-three/SectionThreeSteerState.lean) adds the
   logarithmic grid shifts to $\Delta$. [Flex.steer_balance](../section-three/SectionThreeSteerFlex.lean)
   proves contraction of the imbalance under this update.
   [Steer.step](../section-three/SectionThreeSteerStep.lean) propagates
   the side and width estimates with rounding.

3. **From probability to a formula.** [Occupancy.multi](../lean-real/OcMultiStart.lean)
   restarts the output at $X$ on each root. [Grow.Earn](../lean-real/GrowYield.lean)
   measures the fraction of entering area recovered in full rows.
   [Steer.suffix](../section-three/SectionThreeSteerSuffix.lean) passes the
   first root to the induction. The proof charges $(4m+2)/x$ for $m$ roots.
   [Grow.forest_at](../lean-real/GrowTop.lean) rounds up the number of
   copies, shares the second input and crops the rows.

**Width estimates in Lean.** For square sides the second estimate
at $a=1$ gives the sharper width bound [following (13)](../../main.pdf#page=23).
Lemma 3.1 only needs the single root on [page 21](../../main.pdf#page=21).
The third estimate at $u=0$ gives Theorem 1.3. The additional width bounds
below use the same finite occupation law and are uniform over fields
and over the indicated aspect interval.

* For a deficit $u$ with $u/\sqrt y\to\infty$,
  [Grow.deficit_width](../lean-real/GrowBelow.lean) gives
  $(1+o(1))N^2$ terms at log width $\kappa y-u$. Use $q=1$ and
  [test at $B=-u/2$](../lean-real/GrowDeficit.lean).
  [Occupancy.multi_tail](../lean-real/OcLowerTail.lean) bounds failure
  by $e^{-u^2/(65536y)}$ when $128m\le u\le y$ and $S\le2y$.
  For larger deficits, [Grow.deficit_limit](../lean-real/GrowLimit.lean)
  shows the error still vanishes with the deficit capped at $y$.
  Cropping gives the requested width.
* For fixed $a\ge1$, [Grow.power_deficit](../lean-real/GrowBelow.lean)
  gives at most $(1+128/y^a)N^2$ terms at deficit
  $C_a\sqrt{y\log_2(2+y)}$. [Grow.precision](../lean-real/GrowPrecision.lean)
  takes $x=y^{a+1}$ so $42\ell/x\le y^{-a}$.
  [Grow.power_tail](../lean-real/GrowPower.lean) bounds the failure
  probability by another $y^{-a}$.
* For eventually nonnegative $u=o(\sqrt y)$,
  [Grow.extra_width](../lean-real/GrowResult.lean) gives at most
  $(2+C(\ell^3+u)/\sqrt y)N^2$ terms at log width $\kappa y+u$ with
  $x=y$. The constant precedes the choice of $u$.
  [Grow.Window.surplus](../lean-real/GrowSurplus.lean) takes $q=2$.
  Conditional on the cuts, independent fair bits select the noninitial
  runs that count toward $T_*$. Lean bounds the
  [mean initial delay](../lean-real/OcMultiBounds.lean) and counts long
  runs using [disjoint pairs of intervals](../lean-real/OcShortfall.lean).
  The [interval estimate](../lean-real/OcFair.lean) yields
  [Occupancy.multi_lower](../lean-real/OcMulti.lean), a probability of
  at least $1/2-4000(B+m)/\sqrt y$ for $B\ge1$. Setting $u=0$ gives
  Theorem 1.3. [Grow.of_sharp](../lean-real/GrowSharp.lean) handles
  bounded $N$ by direct multiplication.

The first two statements concern term counts. [Lemma 3.1](../section-three/SectionThreeUniform.lean)
uses the explicit width and term count from [paper_seed](../section-three/SectionThreeSeed.lean).
[uniform_seed_degree](../section-three/SectionThreeDegree.lean) clears
rational denominators and treats the finitely many exceptional characteristics
over their prime fields.

**Theorem 1.4.** In [Lemma C.3](../../main.pdf#page=24),
[split_clock](../section-three/SectionThreePoissonCounts.lean) identifies
the conditional count laws. [vol_perm](../section-three/SectionThreeExchange.lean)
proves exchangeability of continuous spacings. [ordered_lower](../section-three/SectionThreeOrdered.lean)
allocates them by label. [match_mass](../section-three/SectionThreePoissonMatch.lean)
uses Cauchy–Schwarz and [typical_mass](../section-three/SectionThreeTypical.lean)
covers $T/2\le m\le 2T$. [sampled](../section-three/SectionThreeCoupling.lean)
compares the continuous and step clocks, allowing multiple arrivals in
a step. The [occupation estimate](../section-three/SectionThreeContinuous.lean)
is $1/(8(2T+1)^2)$ for $T\ge100$ and maximum step length at most $5/(2T)$.
[Poisson.border_gains](../section-three/SectionThreePoissonFinal.lean)
proves the joint bound $x^{-20}$. The same file gives the general and
square rank bounds. The [base library](../lean-real/GroupRefreshGlobal.lean)
has an independent finite counting proof.

For $\beta\ge 1/2$ and $N\ge4$,
[Poisson.columns_ceil and columns_large](../section-three/SectionThreePoissonColumns.lean)
give $N^{1+\beta+1/(4\beta)}2^{O((\log_2\log_2 N)^2)}$ for either rounding of
the width. [Poisson.columns_le](../section-three/SectionThreePoissonColumns.lean) uses a
cyclic permutation when the third dimension is largest. Replacing
$\beta$ by $\beta+1/x$ pays at most one additional bit of log rank
for the ceiling.

In the separate note,
the former M.1, A.3, L.6 and N.1 are S1.1, S1.3, S2.1 and S3.1 respectively.
[TiltBoundary](../lean-real/TiltBoundary.lean) gives the upper bounds
of S1.3 from the [three-step transfer](../lean-real/FullTransfer.lean).
The stronger error estimate of S1.1 uses a different argument.

## Theorem 1.1 from the integer list in Lemma D.3

[Paper.lean](../lean-real/Paper.lean) imports the public results. For equal outer exponents and zero tilt,
[LinearConstruction](../lean-real/LinearConstruction.lean) proves the
short list, the cost bounds and their consequence for Theorem 1.1.
Here is the dependence on the three runs.

```text
B,E    binary split → rounded histories → three runs
                            ↓
E      packed restriction over a localization
            ↓
F      one routed split for all three maps
            ↓
       unit coefficients → jobs → windows → packed blocks
            ↓
       graded program with ℓ ∑τᵢ ≤ Cn
            ↓
F      power → stop paths → project and merge integer networks
            ↓
D.3    Short list → grid of blocks → group vectors by first form
            ↓
       Lemma 2.2 → panel costs → crop → fixed width below 1/2
```

**Rank and dimensions.** [BudgetTransfer.three_runs](../lean-real/ThreeRun.lean)
takes an integer C ≥ 184801. For sufficiently large n and Φ ≤ d ≤ n⁵
it gives a valid integer formula with I copies, dimensions x, y, k and
at most Ixy · 2^((7C+15208)d) terms. The same witness bounds the
padded slot count by Ixy · 2^(20002Φ) for every allowed padding.
The proof uses [three_run_rank](../lean-real/IntegralRank.lean) for
the integer identity.

**Three sparse maps.** [PackedRows](../lean-real/PackedRows.lean)
specifies a graded first map and two vector maps for the same rank
formula. Each program must reproduce its leg on every basis input
at the indicated product ports. [SingleFactor](../lean-real/SingleFactor.lean)
powers the factors and passes the wiring to the list construction.

**The grade bound.** [ConstructionAt](../lean-real/SymmetricList.lean)
specifies a family of sparse maps for the symmetric, untilted factor.
The last parameter bounds ℓ ∑τᵢ in [Seed.weight](../lean-real/SingleFactor.lean).

| Result | Conclusion | Additional hypothesis |
| --- | --- | --- |
| [polynomial_construction](../lean-real/ChainBudget.lean) | ℓ ∑τᵢ ≤ n^C | None |
| [window_evaluation](../lean-real/LinearConstruction.lean) | One reader for the physical windows and the two companion maps | None |
| [construction_of_windows](../lean-real/ChainWindowResult.lean) | ℓ ∑τᵢ ≤ Cn | `WindowEvaluation` |
| [linear_construction](../lean-real/LinearConstruction.lean) | ℓ ∑τᵢ ≤ Cn | None |
| [symmetric_list](../lean-real/LinearConstruction.lean) | Integer identity, extra forms and addition costs in D.3 | None |

The direct computation [gradedX](../lean-real/VectorBranchGrade.lean)
charges each sparse layer and digit value. The [block construction](#the-block-construction)
uses one common grade on the retained rows of a block.
[Prefix.within](../lean-real/ChainBlockBill.lean) sums the charges.
[GroupLoaders](../lean-real/GroupLoaders.lean) appends the initial
transforms and reaches all three rank ports.
[construction_at](../lean-real/PackedRows.lean) then supplies the seeds.

**Equal sides in D.3.** The earlier short list
remains useful for this Lean proof. [ExactCopies](../lean-real/ExactCopies.lean) computes the
surviving copies. [BudgetTransfer.linear_budgets](../lean-real/LinearConstruction.lean)
gives the upper and lower bounds used by
[ShortListScale.short_list](../lean-real/ShortListScale.lean).
Lean chooses n before L, sets q = ⌊(1−η) log₂ L / n⌋ and obtains
the saving c = 1/(4n³) in the fraction of extra forms. It transports
the list and networks to every field.
[BudgetTransfer.three_run_short](../lean-real/LinearConstruction.lean)
proves the statement for every 0 < η < 1/2.
[BudgetTransfer.short_list](../lean-real/PlainTransfer.lean)
also gives the arithmetic conclusion from the weaker `SingleFactors`
input, which charges each fixed scalar multiplication one operation
and needs only one-sided size bounds.

**Theorem 1.1 from D.3.** With h = ⌊√I⌋,
[ShortGrid.trim](ThinMatmul/ShortGrid.lean) removes the unused copies'
ordinary entries and all terms that would read them. This leaves
exactly (h C₁)(h C₂) + e first forms. The e extra forms may still
depend on the zero-padded input. [ShortGrid.square](ThinMatmul/ShortGridSquare.lean)
uses the same panel program for both cost bounds.
[ShortGrouping.fixed_width](../lean-real/ShortGrouping.lean) instantiates
the estimates, handles small N directly and proves correctness for
the Mathlib matrix product.
[BudgetTransfer.symmetric_fixed](../lean-real/SymmetricList.lean)
runs the entire implication from `Construction` through this step.
[BudgetTransfer.fixed_width](../lean-real/IntegralInput.lean)
does the same from `SingleFactors`.
[BudgetTransfer.three_run_fixed](../lean-real/LinearConstruction.lean)
supplies `Construction` and leaves just 0 ≤ β < 1/2 as the hypothesis.

| Manuscript | Checked construction | Result |
| --- | --- | --- |
| E | [Tilted traces](../lean-real/TiltChoice.lean) and [packed factors](../lean-real/TiltPacked.lean) | Unequal outer sides and every allowed tilt |
| F | [Routed readers](../lean-real/TiltRows.lean) and [concrete blocks](#the-block-construction) | One choice of split on all three legs |
| F and I | [Integral lists](../lean-real/TiltList.lean) and [integer costs](../lean-real/PlainCost.lean) | Both list bounds after projection and merging |
| D.4 | [Signed composition](../lean-real/StraightProduce.lean) and [three substitutions](../lean-real/FullTransfer.lean) | A concrete circuit for each permitted scale |
| D.1 and D.2 | [Gap bounds](../lean-real/GapCircuit.lean) | Uniform work and product saving |
| Companion S1.3 | [Boundary estimates](../lean-real/TiltBoundary.lean) | Sharp upper bound via the earlier paired construction |
| G | [Mixed Fourier programs](../lean-real/StraightRootsAll.lean) and [actual itineraries](../lean-real/CurveItinerary.lean) | [Growing and fixed shapes](../lean-real/StraightFinal.lean) |
| Section 5 and H | [Biadditive evaluation](../lean-real/GapUniversal.lean) and [packed machines](../lean-real/RamScriptTime.lean) | Integer identities, arithmetic setup and execution, with root generation time separate |

[rank_lower_column](../lean-real/RankLower.lean) recovers the entire
left matrix from evaluations against one output column. The dimension
bound applies even to separated functions. `square_rank_lower` gives
the N² lower bound in the introduction.

## Example 2.1, two columns

The declaration checks the three calls per block row in
[Example 2.1](../../main.pdf#page=5).
The Hopcroft–Kerr product count is a separate historical comparison.

| Step | Lean declarations | What Lean checks |
| --- | --- | --- |
| Operation model | [`Form`, `Schedule`, `Circuit`](ThinMatmul/Circuit.lean) | A finite schedule covers all product wires and all outputs. Each slot contributes its own preparation or decoding work. |
| Joint products | [`Joint.forward_eval`, `Joint.backward_eval`](ThinMatmul/Joint.lean) | One table of products yields both `Ma` and `Mᵀb` by subtracting the two families of corrections. |
| Three calls per block row | [`Block.decode_eval`](ThinMatmul/Block.lean) | The direct, transposed and combined calls on `A`, `Bᵀ` and `A+Bᵀ` recover both columns. |
| Arbitrary input size | [`Padding.dot_split`, `Padding.unpad`](ThinMatmul/Padding.lean) | Padding the contraction with zeros preserves the dot product. Every valid output row is read from its own block row and local position. |
| Circuit and costs | [`TwoColumns.correct`, `TwoColumns.exact_products`, `TwoColumns.products_bound`, `TwoColumns.work_bound`, `two_columns`](ThinMatmul/TwoColumns.lean) | The same circuit computes every output at both stated costs. |
| Evaluating the stored products | [`Circuit.table_length`, `Circuit.run_eq`, `TwoColumns.run_correct`](ThinMatmul/Execution.lean) | The list of computed products has the charged length. Reading it during decoding produces the claimed matrix entries. |

The product indices of one joint call form a disjoint sum of an
`s × s` grid and two vectors of length `s`. Each grid entry costs at
most two additions before multiplication. Each correction uses at most
`2s` additions, including preparation of the sums of matrix entries.
This gives the `6s²` bound in `Joint.input_cost`. Each joint output uses
at most `s+1` further operations. Consequently `Block.decode_cost`
charges at most `4s+7` per final output. With six calls and `2n` outputs,
`TwoColumns.work_explicit` bounds the cost by

```text
6(s²+2s) + 6 · 6s² + 2n(4s+7).
```

This deliberately counts the addition of the initial zero in a sum and
repeated preparations of the same linear form. Even this upper bound is
at most `76n²`. The exact product formula uses `s = (n+1) / 2` with
integer division. The bound on `2P` follows by squaring `2s ≤ n+1`
for positive `n` and checking zero separately.

## Companion Lemma 2 and manuscript Lemma A.1, successful cyclic starts

[`CyclicScans.period_le_starts`](ThinMatmul/CyclicScans.lean) proves
that a period of total score `T` with individual scores at most `R`
has `k` successful starting positions satisfying `T ≤ kR`.
`succeeds_iff` defines success by all prefix sums being nonnegative.
The proof uses a finite moving window of partial sums.
`shared_scans` applies this to `T ≥ dγ`.
`marked_starts` assigns scores `2−η` and `−η` to the marked and
unmarked positions respectively. A word with at least `dη` marks has
`2k ≥ dη`. These lemmas work over a linearly ordered commutative ring.

## Companion Lemma 2 and manuscript Lemma A.1, counting words

[`WeightedRows.word_mass`](ThinMatmul/WeightedRows.lean) factors the
total weight of length-`d` words as the `d`th power of the sum of letter
weights. With nonnegative weights in a linearly ordered commutative
semiring, `count_by_weight` bounds the number kept times a supplied
weight threshold by that total. The hypothesis requires a proof that
each retained word meets the threshold.

With `m` ordinary letters and `r ≤ m` marked letters, the marked-row
instance uses weight `m` for a mark and `r` otherwise. Thus a word with
`k` marks weighs `m^k r^(d−k)`, and the total is `(2mr)^d`.
The formal theorems take the following integer hypotheses.

| Theorem | Sufficient condition | Number of words with at least `t` marks |
| --- | --- | --- |
| `requested_rows` | `16^d r^t ≤ m^t` | `count · 8^d ≤ m^d` |
| `surviving_prefixes` | `4^j r^t ≤ m^t` | `count · 2^j ≤ m^j` at length `j` |

To use the paper's real parameters, take `t = ceil(ηd)` in the first
row and `t = ceil(ηj/2)` in the second. The paper assumes
`r ≤ m · 4^(−2/η)`, so `r^t ≤ m^t · 4^(−2t/η)` gives both sufficient
conditions. [Panel](../lean-real/Panel.lean) proves both comparisons
and the resulting count bounds for every real η > 0.
The second bound counts all prefixes whose final score is nonnegative.

## Companion Lemma 2, finite scan budget

[`ScanCost.marked_scans`](ThinMatmul/ScanCost.lean) combines both counting
bounds with cyclic coverage and a sum over all scan levels. Write
`η = a/b` with positive integers `a,b`. Its single size hypothesis is
`16^b r^a ≤ m^a`. For every depth `d` it proves the following bounds.

* At most `m^d / 8^d` words have at least `ηd` marks.
* Every such word has at least `ηd/2` successful starting positions.
* With row-map cost budget `mL`, the summed budget of all `d` scans is
  at most `2d m^d L`.

The integer score of a mark is `2b−a`, and every other score is `−a`.
`prefix_iff` identifies a nonnegative score with the mark cutoff.
`retained_le` bounds the number passing every prefix test by the number
passing only the last test. At depth `j < d`, each retained prefix is
charged `m^(d−j) L`. The resulting level budget is at most
`m^d L / 2^j`. The proof of `work_bound` sums these budgets by finite
induction after clearing powers of two.

For a real `η` and fixed `d > 0`, one may also take `a = ceil(ηd)` and
`b = d`. This leaves the requested set unchanged and guarantees at
least as many starts as the paper requires. The power hypothesis follows
from the first row of the table above. [RealMarked](../lean-real/RealMarked.lean)
proves this conversion, including the equality case. It also rounds
a real cost allowance L ≥ 1 at a cost of at most a factor two.

## Companion Lemma 2, computing the rows and the transpose

[Transpose.Network](ThinMatmul/Transpose.lean) represents a linear map
by an ordered list of register updates over a commutative ring. Multiple
ports can share a register. The model charges one addition per input
when initializing the registers. The theorems `transpose_of_rows` and
`cost_transpose` establish the transposed matrix and the exact identity

    reverse cost + number of inputs = forward cost + number of outputs.

Take a network with m inputs, m unmarked outputs, r marked outputs and
cost at most mL, with L ≥ 1. Under the integer gap above, Lean checks
the following algorithms for a single array.

| Theorem | Result | Arithmetic cost at most |
| --- | --- | --- |
| [ScanCircuit.forward_matrix](ThinMatmul/ScanCircuit.lean) | Every requested row agrees on arbitrary inputs with the tensor matrix defined by the network. | 2d m^d L |
| [ScanCircuit.backward](ThinMatmul/ScanCircuitReverse.lean) | The reverse algorithm returns the sum against the requested rows, counting each once. | 5d m^d L |

[ScanCircuitTensor](ThinMatmul/ScanCircuitTensor.lean) connects successive
axis maps with the products of matrix entries. All work
estimates count the scheduled arithmetic with sharing. They exclude
generating the schedules and running the Lean evaluators.
[MarkedRows.single_and_shared](../lean-real/Scans.lean) collects the
count and both directions for one array and all B ≥ d at the real
cutoff ηd for 0 < η ≤ 1 and positive d.

## Lemma 2.2 and Appendix A

**Constructing packets.** [Sampler.exists_layer](ThinMatmul/SamplerGraph.lean)
supplies the graphs used for peeling. The sampler counting argument
guarantees coverage against every allowed erasure pattern.
[PacketPeeling](ThinMatmul/PacketPeeling.lean) checks the recovery
schedule over abelian groups. [RecursivePacket.packet_code](ThinMatmul/RecursivePacketScans.lean)
combines the recursive code, sampling and decoder. For 1 ≤ k ≤ d and
Dk ≥ 2304d, it supplies w with d/8 ≤ w ≤ d, d packets of D symbols,
and costs at most 96w on both sides. The code works for every set of
at least k packets. [RecursivePacket.real_packets](../lean-real/Scans.lean)
uses D = ⌈2304/χ⌉ and k = ⌈χd⌉ for every real 0 < χ ≤ 1 and d > 0.
The proof of existence gives no search-time bound.

**Sharing.** [MarkedRows.marked_rows](ThinMatmul/MarkedRows.lean)
supplies the code itself. For 0 < a ≤ b and d > 0, one code works for
every B ≥ d. With η = a/b, the two cost bounds are
100·16·4609 B m^d L / η and 401·16·4609 B m^d L / η. The theorem
also proves the row count and both coefficient formulas. It uses
[forward scans](ThinMatmul/PacketScans.lean) and a
[transposed decoder and encoder](ThinMatmul/PacketTranspose.lean).

**General scores.** [SharedScan.general](../lean-real/ScanGeneral.lean)
proves Lemma A.1 with a separate row set and matrix at each digit.
For $0<\rho<1$ the [weight bound](../lean-real/ScanMass.lean) gives at most
$(\rho m e^{-\gamma})^d$ requested rows. The [work bound](../lean-real/ScanBill.lean)
is $40000 Bm^d LR/((1-\rho)^2\gamma)$. Here $mL$ bounds the cost of one
factor. For polynomial matrices with at most $M$ rows and degree at most
$D$, take $L=2(M+1)(D+1)^2$.

[Each cyclic scan](../lean-real/ScanRun.lean) evaluates a [partial tensor
row](../lean-real/ScanTensor.lean). At depth $j$, [shared_layer](../lean-real/ScanLayers.lean)
uses one call per retained row prefix and remaining column suffix.
[scan_degree and scan_coeff](../lean-real/ScanCoeff.lean) bound the
degree by $jD$ and compute the next coefficients over the field.
One [packet encoder](../lean-real/ScanPacket.lean) serves all rows.
[Decoding](../lean-real/ScanReadback.lean) uses the same successful
starts for each coefficient, including in the last padded batch.

For the repeated factor with $\rho=1/2$, the companion also treats
separate scans and transposes.

[WeightedScan.lemma_B1](ThinMatmul/WeightedScan.lean)
includes the single-array bound 2d m^d L, the exponential row
count, and the shared bound for B ≥ d. It takes an ordered scalar ring
with a monotone multiplicative exponential on sums.
[WeightedScan.shared_both](ThinMatmul/WeightedScanTranspose.lean)
also gives a transpose using a scatter only on retained extensions.
[WeightedScan.real_scores](../lean-real/Scans.lean) instantiates both
results with real scores and the real exponential function.

**Narrow panels.** [Narrow.rectangular](ThinMatmul/Narrow.lean)
selects the maximum allowed width, pads the column dimension and
projects onto the requested outputs. It needs only u = min(a,b) > 0
and m^262144 ≤ u. For the actual panel of width v,
[Panel.thin_work](ThinMatmul/PanelWork.lean) proves P v ≤ ab(v+15)
and work ≤ 10^11 ab. Both bounds use the same plan. The main ingredients are

| Step | Checked result |
| --- | --- |
| Digit sets and layouts | [PanelBlocks](ThinMatmul/PanelBlocks.lean) constructs both families of masks with the required separation. |
| Signed recovery | [PanelRecovery](ThinMatmul/PanelRecovery.lean) checks inclusion–exclusion, storage and the cost of each recovery. [DisjointRecovery](ThinMatmul/DisjointRecovery.lean) proves disjointness for different requests. |
| Product wires | [PanelTable](ThinMatmul/PanelTable.lean) evaluates the shared products, including corrections, and recovers each requested action. |
| Arithmetic | [PanelShared](ThinMatmul/PanelShared.lean) supplies the two scans. [PanelFast](ThinMatmul/PanelFast.lean) proves that their implementation agrees with the plan, and [PanelFastCost](ThinMatmul/PanelFastCost.lean) bounds its work. |
| Ordinary indices | [PanelMatrix](ThinMatmul/PanelMatrix.lean) and [PanelTiles](ThinMatmul/PanelTiles.lean) handle the rectangular edges and partial sums. |

[Panel.thin_biadditive](ThinMatmul/PanelRank.lean) gives correctness and
the product bound for any biadditive map. The shared work proof uses
commutative rings. [Panel.separate_scanner](ThinMatmul/PanelScans.lean)
gives the separate scans with their extra factor d. [Panel.signed_panel](ThinMatmul/SignedPanelWork.lean) constructs
both implementations for the same plan, proves that the shared maps
are signed and gives the separate cost 500 (⌊log₂ u⌋+1) ab.
[Panel.narrow_panels](../lean-real/Panel.lean) takes v = ⌊u^(1/262144)⌋
and proves the relative product overhead at most 30 u^(−1/262144).
The same plan works over every commutative ring.

## Grouping vectors and separate scans

[Recipe.grouping](ThinMatmul/GroupedRectCost.lean) charges each first
form once per batch of block positions, including a partially filled
last panel. It proves the number of panels times their width is at most
the list size times that width plus the number of terms. The product
count and work refer to the same panel plan. [Recipe.crop_correct](ThinMatmul/GroupedRectCrop.lean)
allows unequal long sides and a smaller output width.
[GroupedRect.from_list](ThinMatmul/GroupedRectNetworks.lean) supplies
dense networks to prove the product bound without an efficiency
assumption. [Panel.separate_scanner](../lean-real/Panel.lean) treats
the separate-scan panel cost. The shared-scan estimate appears in Lemma A.1.

## Theorem 1.1 via the finite formula

The proof uses shared scans. [FixedExponent.fixed_exponent](ThinMatmul/FixedExponent.lean)
takes `FixedExponent.Lemma31`, proved by [RealScores.finite_formula](../lean-real/ThinMatmulReal.lean).
For each integer h > 2, a single bound B must work over every field.
[FiniteFormula.Good](ThinMatmul/FiniteFormula.lean) requires a correct
scalar identity with parameters

```text
2 ≤ b ≤ B,    k ≤ b,    b^(h−2) ≤ k^(2h)
r^h ≤ (b²)^h b,         16^h e ≤ b²
```

Here r is the number of terms and e the number of additional first
forms. These are the bounds of companion Lemma 1 at η = 1/h.

1. [FiniteFormula.compile](ThinMatmul/FiniteFormula.lean) pads the term
   list if necessary. [DenseNetwork](ThinMatmul/DenseNetwork.lean)
   implements the first map with a single scratch register.
2. [PowerFormula](ThinMatmul/PowerFormula.lean) proves the tensor identity
   on arbitrary arrays. [FirstForms](ThinMatmul/FirstForms.lean) expands
   words with few marks and proves the count before cancellation.
3. [PanelSchedule](ThinMatmul/PanelSchedule.lean) proves the grouping
   inequality, including partially occupied panels.
   [BlockProgram](ThinMatmul/BlockProgram.lean) stores vectors, scaled
   requests and sums before use. [BlockCost](ThinMatmul/BlockCost.lean)
   bounds work and products. [Reduction](ThinMatmul/Reduction.lean)
   supplies one shared code for these arrays.
4. [Scaling](ThinMatmul/Scaling.lean) chooses powers of the seed side.
   [ScalingCost](ThinMatmul/ScalingCost.lean) handles both padding losses.
   [Crop](ThinMatmul/Crop.lean) proves equality with the ordinary finite
   matrix product. [AllSizes](ThinMatmul/AllSizes.lean) handles the
   bounded initial range by direct multiplication.
5. For p/q < 1/2, `cofinal` takes z = 4p and uses the width
   m^(2(z+2)) ≤ N^z. With θ = 1/t and t = 262144, the seed uses
   h = 8t(z+2). The integer r in the theorem conclusion is an error
   denominator, separate from the seed's wire count. The work and
   rank constants precede the field quantifier.

The work convention charges the arithmetic of a shared circuit.
The entries of a scheduled table are reused, and fixed weights are
circuit constants. A multiplication of a vector entry by such a weight
is charged.

[FixedWidth.cover](../lean-real/Theorem11.lean) chooses a rational
p/q between β and 1/2. `floor_width` proves ⌊N^β⌋^q ≤ N^p, and
`products` converts N ≤ r^E into the real saving λ = 1/E.
`FixedWidth.matrix` identifies the finite sum with Mathlib multiplication.
The program costs come from the component schedules. The formalization
does not compile those schedules to machine instructions.

## Appendix B and the finite formula companion

**Two labels in [Appendix B](../../main.pdf#page=15) and the companion.** The parent dot has
size p. Some files index it as p′+1, so their ordinary multiplicity is
p′+2. Only two labels occur, represented by 0 and 3.

| Result | What Lean verifies |
| --- | --- |
| B.1 | [BinarySplit](ThinMatmul/BinarySplit.lean) telescopes the same shifted differences that the paper groups by total degree. [BinaryBasis](ThinMatmul/BinaryBasis.lean) proves the kernel identity, inverse decomposition and both diagonal actions over additive groups. [lift_entries](ThinMatmul/BinaryFinite.lean) gives the individual monomial lifts. |
| B.2 | [BinaryRatios](ThinMatmul/BinaryRatios.lean) proves the dimension fractions, the ratio table and both gains. `binary_eq` shows that subdividing the ordinary block preserves its mean gain for any bias below one. |
| Companion D.1 | [BinarySplit.batch](ThinMatmul/BinaryFinite.lean) constructs the binary restriction and returns both counts, with the whole-group floors and a tag bound. [BinarySlots](ThinMatmul/BinarySlots.lean) bounds the source and target reader spaces. |
| Rounding | [BinaryComparison](ThinMatmul/BinaryComparison.lean) compares type classes at the same exchange count. [BinaryDigits](ThinMatmul/BinaryDigits.lean) bounds the loss of type mass and whole digits. |
| F.1 and companion D.2 | [SpareCopies.independent_copies](ThinMatmul/SpareTensor.lean) checks tensor shears, signed swaps, padding, the live copies and all the spare addresses. |

[BinaryRefinement](ThinMatmul/BinaryRefinement.lean) divides the p+1
ordinary channels into groups of sizes p−1, 1 and 1. It proves triangular
order, diagonal coefficients and factorization through the binary bases.
[BatchRestrictionFactor](ThinMatmul/BatchRestrictionFactor.lean)
uses these maps for the tensor restriction. To recover the ordinary
component of a general row vector g, first subtract the lift of Q(g).
[LayerSplitBasis](ThinMatmul/LayerSplitBasis.lean) verifies both inverse
identities and [LayerSplitEntry](ThinMatmul/LayerSplitEntry.lean) matches
the coefficients of both graded readers to the tensor restriction.
[ProofAudit](../lean-real/ProofAudit.lean) follows the dependency graph
of `fixed_width`, checks for the new restriction and both readers,
and rejects dependencies on the old encoder, decoder and four-block
identity. The mirrored schedule still uses four names for the groups.

**The construction used by Theorem 1.1.** To follow it backwards, start at
[FixedConstruction](ThinMatmul/FixedConstruction.lean). `MultiState.family`
produces arbitrarily large scales and `MultiState.realize` supplies the
witness at each scale. [MultiConstruction](ThinMatmul/MultiConstruction.lean)
then proves the `Construction.Supply` premise used by the extraction
theorem. No stage, size or finite-formula hypothesis reaches `fixed_width`.

1. **Fields.** [SmallField](ThinMatmul/SmallField.lean) gives a small
   subfield mapping to the coefficient field in any universe.
   [Extension.sufficient](ThinMatmul/Extension.lean) constructs enough
   interpolation points, using [quadratic extensions](ThinMatmul/QuadraticField.lean)
   with explicit [coordinates](ThinMatmul/QuadraticCoordinates.lean).
2. **A single batch.** [PolynomialSplit](ThinMatmul/PolynomialSplit.lean)
   gives the four triangular blocks. [Interpolate.batch](ThinMatmul/InterpolateSize.lean)
   verifies interpolation, the integer square test, counts and tag
   bound. [BatchCanonicalRestriction](ThinMatmul/BatchCanonicalRestriction.lean)
   realizes the tensor restriction.
3. **Composition.** [MultiChoose](ThinMatmul/MultiChoose.lean) selects
   actual factor positions. [MultiSchedule](ThinMatmul/MultiSchedule.lean)
   follows both families and [MultiHistory](ThinMatmul/MultiHistory.lean)
   composes all three legs. [MultiPlan](ThinMatmul/MultiPlan.lean)
   gives correctness for independent matrix products.
   [MultiRepeat](ThinMatmul/MultiRepeat.lean) restores the reserved copies.
   [MultiRank](ThinMatmul/MultiRank.lean) also proves a separate finite
   rank theorem without bounding the number of distinct first forms.
4. **Sizes.** [PopulationParameters](ThinMatmul/PopulationParameters.lean)
   fixes n⁸ roots per family, ℓ = ⌈log₂ n⌉, 8192 n⁸ℓ² initial bits
   and 12ℓ n⁸ reserved bits. [PopulationInformation](ThinMatmul/PopulationInformation.lean)
   controls the rounded type class, [PopulationWidth](ThinMatmul/PopulationWidth.lean)
   the mirrored width, and [PopulationSizes](ThinMatmul/PopulationSizes.lean)
   the simultaneous inequalities after discarding incomplete groups.
5. **The first map.** [MultiGenerate](ThinMatmul/MultiGenerate.lean)
   equips the schedule with slot bounds. [LayerSelected](ThinMatmul/LayerSelected.lean)
   and [MultiTrackHistory](ThinMatmul/MultiTrackHistory.lean) track
   at most two passes per batch. [LayerSpecialized](ThinMatmul/LayerSpecialized.lean)
   implements those same maps by graded layers, with the necessary
   spare space and fan-in bounds.
6. **The formula.** [FiniteCutsStorage](ThinMatmul/FiniteCutsStorage.lean)
   bounds the retained slots. [FiniteCutsPaths](ThinMatmul/FiniteCutsPaths.lean)
   bounds the paths per output. [StagedFormula](ThinMatmul/StagedFormula.lean)
   turns each path into a scalar product. [Descent](ThinMatmul/Descent.lean)
   and [BaseChange](ThinMatmul/BaseChange.lean) return to the original
   field. [Copies](ThinMatmul/Copies.lean) combines independent copies
   and [SeedSizes](ThinMatmul/SeedSizes.lean) proves the four seed bounds.

## Quantitative results and extensions

[Cascade.below_threshold](../lean-real/GapCircuit.lean) proves D.1 and D.2
together. Choose a closed interval [δ, 1−δ] for the outer ratio. The
same positive constants R and K then work for every ratio in that
interval, every gap ε in (0, κ] and every integer N ≥ 2. Put
P(ε) = (2/ε)√(2/ε) log₂(2/ε). The circuit has work at most
N² 2^(R P(ε)) and at most N²(1 + 2^(R P(ε)) N^(−ε³/K)) products.
[Cascade.below_cutoff](../lean-real/GapCutoff.lean) keeps the same
program. For log₂ N ≥ K₁ ε^(−9/2) log₂(2/ε), with K₁ = 4√2 R K,
its product count is at most N²(1 + N^(−ε³/(2K))).
[GapUniform](../lean-real/GapUniform.lean) uses a fixed tilt when
the next scale would exceed the available logarithmic size.
[TiltBoundary](../lean-real/TiltBoundary.lean) specializes the
[three-step circuit](../lean-real/FullTransfer.lean) to the earlier paired
upper bounds at and above the boundary.
The following intermediate results explain how the proofs fit together.

* **Appendices [D](../../main.pdf#page=26) and [E](../../main.pdf#page=28).** [Gains.balancing](ThinMatmul/GainsBalance.lean)
  bounds the two discrepancies by 2 + 4 Σt³ and 10 + 1032 Σt³.
  [Gains.balancing_real](../lean-real/RealBalance.lean) applies to arbitrary
  positive real steps through 1/2 with the earlier-step bound of Lemma E.1.
  [GainsPair](ThinMatmul/GainsPair.lean) checks divergence loss and pair
  updates. For n ≥ 257 and M² ≤ n,
  [SharpGains.ranked_loss](../lean-real/SharpGains.lean) bounds the
  natural-log divergence for each history of s roots by
  (s/n)(M² ln 2 + 9M). The proof handles the extra first exchanges
  in the dyadic schedule. `three_runs` sums the bound for three
  independently ranked histories with a total of 2d roots.
  [Shape](../lean-real/Shape.lean) proves the rescaling of
  dimensions, gap and product saving. [TiltChoice](../lean-real/TiltChoice.lean) chooses the rounded traces
  and [FullTransfer](../lean-real/FullTransfer.lean) composes the lists.
* **Lemma E.2.** [paired_gains](../lean-real/PairJoint.lean) fixes
  the second moves once. E.2 uses the gain table from B.2 and the
  batch conclusion at f = 1/2. The stronger probability estimates
  appear in the proof of S2.1.
  For every f between 1/2 and 3/4 the
  [mean error](../lean-real/PairPrecise.lean) is at most
  4000(1 + (f−1/2)√n). The [variance](../lean-real/PairMoments.lean)
  about this expectation is at most 128n. At f = 1/2, the
  [same moves](../lean-real/PairCommon.lean) give all three
  batch estimates for every number of roots and every history.
* **Lemma E.3.** C.1 tests agreement by splitting a difference of
  squared distances across the three legs. E.3 uses that identity
  for a single packed digit, allowing an error from lower digits.
  [PackedDigit.Sum.testing_packed_digits](ThinMatmul/PackedDigitSum.lean)
  rounds once per leg, with the common denominator determined by the
  public suffix lengths. For j ≤ B, the three residues modulo 8B⁴ use
  at most (8B⁴)³ copies. Exactly one survives when all proposals are
  correct, and zero survive otherwise. [PackedDigit](ThinMatmul/PackedDigit.lean)
  retains the earlier variant under 6j < B.
* **Lemma E.4.** [packing_batches](../lean-real/PackingComplete.lean)
  chooses the traces once for every admissible depth. The
  [restriction](../lean-real/LowerArea.lean) and the
  [upper bound](../lean-real/TiltAreaTotal.lean) put the loss on X
  between zero and 20000 Φ bits for that same layout.
  [Packed.distinct_points](../lean-real/PointInterpolation.lean)
  takes that layout and fixes the root lengths before the field and
  evaluation points are chosen. At each group it uses
  [PackedReserve.fixed](ThinMatmul/PackedReserve.lean) to discard any
  unused positions, so all choices of distinct points within the
  reservations give the same final dimensions.
  [orders_fit](../lean-real/ReadersComplete.lean) gives the Fourier
  version used for the integral construction in Lemma F.2.
* **Lemma E.4, one family of 2d roots.** [SingleRun.partition](ThinMatmul/SingleRun.lean)
  checks the two cube-root floors and the remaining run. [eventually_paid](ThinMatmul/SingleRunScale.lean)
  proves loan coverage for fixed constants from the two per-run gain
  inequalities. For rounded traces with at most three batches per move,
  [three_counts](ThinMatmul/SingleRunThree.lean) proves ℓJ₀ ≤ 27d,
  ℓ times the batch count at most 18d and at most 12nd digits.
  [initial_copies](ThinMatmul/SingleRunBudget.lean) proves all the
  divisions fit starting with at least 2^(21008dσℓ) copies. It gives
  Iout ≤ Iin ≤ 2^(10264d) Iout together with `nonincrease`.
  [SingleRun.restriction](ThinMatmul/SingleRunGroup.lean) supplies the
  field restriction of a group with the actual two convolution lengths.
  Unused columns have length one. Each participating pair uses its
  own loan, leaving the outside dots for the composition.
* **Lemma E.4, histories and pooling.** For an adaptive choice of active roots,
  [PackedHistory.packed_histories](ThinMatmul/PackedHistory.lean) counts the
  legal histories, separates triples at the first disagreement and recovers
  y from z−H. [PackedHistoryWidth](ThinMatmul/PackedHistoryWidth.lean) bounds
  the unused digits. [Plan.actual_counts](ThinMatmul/PackedBranchCounts.lean)
  checks the counts on each branch. [PackedPool.pooled_block](ThinMatmul/PackedPoolBlock.lean)
  proves the crop fits after both rounding losses.
  [PackedPool.pooled_group](ThinMatmul/PackedPoolAgreement.lean) and
  [PackedBranch.reserved](ThinMatmul/PackedBranchDyadic.lean) supply a common
  reserve with K′ = 29 for the pooled dots, given prescribed dyadic histories
  and batch layouts matching their counts on all three pairs.
* **Lemma E.4, group restriction.** [Tree.pack](ThinMatmul/PackedRestrictionGroup.lean)
  sums the three embedding maps and proves that mixed histories vanish.
  [Group.restriction](ThinMatmul/PackedBranch.lean) builds the field restriction
  between configurations, including sorting, pooled dots and returned copies.
  It takes a group, positive crop parameter, B ≥ 4, batch sizes ≤ B, enough
  digit columns and distinct evaluation points covering each convolution.
  [PackedReserve.group](ThinMatmul/PackedReserve.lean) reserves ⌊(1+n⁻²⁰)P⌋
  copies per convolution of length P. With these caps P̄ the group returns
  (∏ Mₛ)⌊I₋/(∏ P̄ ∏ Tₛ)⌋ copies for every permitted padding. Unused wires
  have zero coefficients and the returned dots also stay fixed.
  [Parallel.configurations](ThinMatmul/PackedBranchCanonical.lean) handles one
  routed batch with room for the incoming digits and shared indices.
  [PackedBranchLabels](ThinMatmul/PackedBranchLabels.lean) checks its grades and
  residues. [PackedLink.packed_window](ThinMatmul/PackedLink.lean) separates
  the histories at a fixed slot for supplied reader data and window cuts.
  [ClockReplay](ThinMatmul/ClockReplay.lean) keeps a fixed root
  identity through moves and [ClockRoot](../lean-real/ClockRoot.lean)
  realizes the schedule with its actual shapes.
* **Lemma E.4, symmetric case with M = 0.** [ActualGains](../lean-real/ActualGains.lean)
  chooses one move policy for all root counts. [TraceGains](../lean-real/TraceGains.lean)
  bounds the three rounded gains. [ZeroTiltChain](../lean-real/ZeroTiltChain.lean)
  tracks the probability mass of the issued words. [RunTicket](../lean-real/RunTicket.lean)
  checks that the integer dot loans fit. [SingleRunSpare](ThinMatmul/SingleRunSpare.lean)
  reserves the shear digits before the first division and restores them
  after the last run. The excess copies are discarded.
  [RunAreaTotal](../lean-real/RunAreaTotal.lean) proves the upper bound
  on first-input loss. [LowerArea](../lean-real/LowerArea.lean) uses
  slice independence in the localization for the converse. In
  `Packed.order_loss` the log₂ ratio of padded to final area lies
  between 0 and 20002Φ for every reserved root order.
* **From E.4 to the rank part of D.3.** [ThreeRun](../lean-real/ThreeRun.lean)
  fixes the traces and dimensions before choosing an excluded prime.
  [ClearRank](../lean-real/ClearRank.lean) clears the three maps.
  [IntegralRank](../lean-real/IntegralRank.lean) projects and combines
  the integer formulas. [SingleFactor](../lean-real/SingleFactor.lean)
  verifies the powered coefficient identity.
* **[Appendix F](../../main.pdf#page=33), initial transforms.** [InitialInterface](../lean-real/InitialInterface.lean)
  gives the coordinate read and write maps of one bundle.
  [GradedSlots](../lean-real/GradedSlots.lean) proves that copying,
  embedding and joining integral programs preserve the required grade
  laws. [RootJob](../lean-real/RootJob.lean) puts the passive coordinates
  and the active bundle in one array. [RootSlices](../lean-real/RootSlices.lean)
  proves the tensor identity on the successive bundles.
  [RootProgram](../lean-real/RootProgram.lean) verifies the full sequence
  on a fixed array and charges the rewiring between bundles.
  [InitialHeights](../lean-real/InitialHeights.lean) bounds every cleared
  edge. [RootLinear](../lean-real/RootLinear.lean) extends the
  coefficient proof to arbitrary finite sums.
  [RootLeft](../lean-real/RootLeft.lean) and
  [IntegralSpareSteps](../lean-real/IntegralSpareSteps.lean) identify
  the actual three legs of the restored formula for every compatible
  block reader. [PackedStart](../lean-real/PackedStart.lean) places
  each original entry in the matrix array, with zeros elsewhere.
  [RootCompletion](../lean-real/RootCompletion.lean) handles the
  shared working array and the two vector layouts.
* **[Appendix F](../../main.pdf#page=33), packed columns.** [IntegralBody](../lean-real/IntegralBody.lean)
  writes the three actual rows of a packed group as column transforms
  of staged data. [BodyColumns](../lean-real/BodyColumns.lean) executes
  these transforms on the reserved grid. Its direct cost bound suffices
  for the vector columns. [ColumnX.build](../lean-real/ColumnXGrid.lean)
  supplies the graded factorization at polynomial fan-in for the
  first input. [ColumnX.actual](../lean-real/ColumnXActual.lean)
  applies it to the compatible orders of the given packed group.
* **[Lemma I.1](../../main.pdf#page=42), common Fourier orders.**
  [common_fourier_orders](../lean-real/OrderCommon.lean) gives a single
  family of orders for factorization, denominator clearing and integer
  projection. It permits any prime exclusion. With no exclusion take
  $p=2$. The proof applies
  [trace_lengths](../lean-real/OrderSupply.lean) to the two roots and
  the nonempty packed columns. It factors each transform in residue
  coordinates and clears positive and negative powers in one localization.
  In the same file, `free_coordinates` proves that the integer coordinate
  map is a bijection by induction over the monic extensions.
  [specialization](../lean-real/OrderSpecialize.lean) evaluates each
  successive extension at a complex root of its prime-power relation.
  [cyclic_height](../lean-real/OrderCyclic.lean) indexes the basis
  monomials by distinct powers of a common root. The Chinese remainder
  theorem gives the index from the exponents in the tower. Inserting
  zeros at unused positions gives a cyclic vector of length $L_*$
  without increasing the largest absolute coefficient.
  [IntegralReservations](../lean-real/IntegralReservations.lean)
  handles root lengths 2ⁿ and 2ⁿ⁺¹ and the nonempty packed columns.
  Under its explicit bit inequalities, `transform_reservations` uses
  the same L + ⌊L/n²⁰⌋ copies for every choice of excluded prime.
  All prime divisors of the common order are at most n²⁶+2. Its maximal
  prime powers are at most n⁴(n²⁶+2). The theorem bounds the Bézout
  coefficients for arbitrary powers. [PaddedTransforms](../lean-real/PaddedTransforms.lean)
  builds a shared algebra over a field and [FourierSupply](ThinMatmul/FourierSupply.lean)
  factors its transforms by the Chinese remainder theorem.
  [digit_reservations](../lean-real/OrderDigits.lean) uses shared prefixes
  of maximal prime powers. `shortParts_spec` identifies the prime-factor
  count with the number of nontrivial Fourier factors.
  [order_budget](ThinMatmul/SingleRunOrders.lean) derives a bound on
  the product of the requested lengths from the actual copy prices.
  [transform_cap](ThinMatmul/SingleRunCap.lean) bounds every nontrivial
  convolution by 2^(1000nℓ²) and identifies it by a digit count and
  an orientation. [three_run_orders](../lean-real/OrderSupply.lean)
  proves that at most 52nℓ lengths suffice. For each excluded prime
  it supplies a common order at most 2^(2456nℓ²). The hypotheses
  are a rounded three-run trace, n ≥ 513, M² ≤ n and Φ ≤ d ≤ n⁵.
  [schedule_orders](../lean-real/OrderVolume.lean) counts repetitions
  in the three runs. Including 2d uses of each possible root length
  gives at most 11620nd nontrivial Fourier factors.
* **Lemma I.1, clearing denominators.** [FourierPower.clear](ThinMatmul/IntegralLayersFourier.lean)
  clears each entry of a forward or inverse power of order at most H
  by multiplying by Lᴴ, assuming the Fourier size divides L and L
  becomes invertible. [IntegralLayersRows](ThinMatmul/IntegralLayersRows.lean)
  scales the identity wires too. [IntegralLayersSupport](ThinMatmul/IntegralLayersSupport.lean)
  preserves allowed predecessors, grades and tensor choices.
  [IntegralLayers.descend](ThinMatmul/IntegralLayersTotal.lean) sums the
  exponents over the three legs and transfers the identity through an
  injective ring map. [IntegralAlgebra](../lean-real/IntegralAlgebra.lean)
  realizes this map for a tower of monic prime-power quotients over ℤ.
  It proves regularity of the common order, constructs simultaneous
  Fourier digits in the localization and projects embedded integers
  back to themselves. [Appendix I](../../main.pdf#page=43) writes
  the tower as a tensor product of prime-power cyclotomic algebras.
  [IntegralHeight](../lean-real/IntegralHeight.lean)
  bounds the multiplication table by one in absolute value. Its
  `cleared_bits` and `prefix_bits` track bit growth through Fourier
  powers and sparse layers.
* **Lemma I.1, prefix and scaling bounds.**
  [prefix_scaling](../lean-real/OrderScale.lean) keeps the allowed moves
  and their predecessors unchanged. Suppose $n\ge 513$, $C\ge 4$ and
  $L_*\le 2^{2456n\ell^2}$. Bound the depth, log fan-in, coefficient
  bit lengths on cleared edges and tensor degree by $n^C$. Each prefix
  on a unit input and each coefficient of a stopped path then has
  power basis coordinates of absolute value at most $2^{n^{3C+1}}$.
  [prefix_bits](../lean-real/IntegralHeight.lean) and
  [path_bits](../lean-real/PathHeight.lean) prove these two bounds
  directly. Both use `Height`, which bounds every power basis
  coordinate separately. Passing to cyclic coordinates preserves
  the bound.
  The proof gives a network for scaling by that element on the free
  integer coordinates. It uses at most
  $2^{3(2456n\ell^2)+(3C+1)\ell+6}$ additions and subtractions.
  [Initial.actual](../lean-real/InitialHeights.lean) gives the
  $n^{29}$ edge bound for the root columns.
  [ChainBounds](../lean-real/ChainBounds.lean),
  [SeedAct](../lean-real/SeedAct.lean) and
  [TiltMeshPlay](../lean-real/TiltMeshPlay.lean) give the bounds for
  the packed groups in the three runs and the fixed-shape construction.
* **Lemma F.2.** [first_input_map](../lean-real/ReadersComplete.lean)
  chooses the dimensions before the excluded prime. In
  [MapAt](../lean-real/ReadersCompleteMap.lean), use p = 1 for the
  version without an exclusion. The order m is coprime to p, all
  its prime factors are at most n^26 + 2 and the coefficient
  identity is multiplied by m^E. The [clearing exponent](../lean-real/ReadersCompleteSeed.lean)
  includes all three networks and satisfies E ≤ n^1004.
* **Lemma F.2, one root.** [ReaderResidueEntries](ThinMatmul/ReaderResidueEntries.lean)
  tracks residues in the binary split maps. [ReaderResidueTranspose](ThinMatmul/ReaderResidueTranspose.lean)
  constructs both diagonal blocks and their inverse transposes.
  [ReaderResidueStep](ThinMatmul/ReaderResidueStep.lean) adds the
  off-diagonal entries and the routed digits. For choices depending
  on earlier digits and matching the current shape,
  [History.fibers](ThinMatmul/ReaderResidueHistory.lean) constructs
  the successive changes of coordinates, including skips and rounding
  tails. [WindowReader](ThinMatmul/WindowReader.lean) executes a list
  of windows on the same physical slots. [WindowReaderProof](ThinMatmul/WindowReaderProof.lean)
  supplies the tensor expansion and the storage bound.
* **Lemma F.2, multiple roots.** [Control.exact_once](ThinMatmul/WindowCalendar.lean)
  enumerates every possible event once. [Control.stage](ThinMatmul/WindowControl.lean)
  builds the corrections from the order and the choices made on earlier
  digits. [Chart.cancel](ThinMatmul/WindowRoots.lean) cancels the other
  roots. [Setup.simultaneous](ThinMatmul/WindowSum.lean) identifies the
  masked input computation with the sum over valid histories. [Config.actual_window](ThinMatmul/RunClockWindow.lean)
  constructs the adaptive two-move timetable for one root family,
  derives the shift and checks the guard on all words.
  [Config.run_eq](ThinMatmul/RunClockGroups.lean) links the ranked
  history to the list used in the copy count.
  [Config.restored](ThinMatmul/RunClockPad.lean) proves that padding
  restores the policy after removal of empty batches.
  [Slice.joint](ThinMatmul/ReaderPolicyRoomJoint.lean)
  bounds the relative rounding loss by n⁻⁵⁰ along each fixed sequence of
  labels for at most 2n windows and 2d roots per window, d ≤ n⁵.
* **Changes of coordinates within a block.** [Budget.physicalBlock](ThinMatmul/ReaderPolicyRoomPartitionBlock.lean)
  partitions each window by its residues and outside axes. It takes a
  coordinate bijection to the common array, agreement of grades up to
  an offset and the policy for each class. It undoes the last window
  first and derives the reversed list of move counts.
  [WindowData.legal_of_initial](ThinMatmul/WindowResetSupport.lean) proves
  that initial support suffices if later validity tests are constant
  within each current class. [Budget.physical_read](ThinMatmul/WindowResetResult.lean)
  then reads the composed sums over histories on arbitrary supported
  tensor inputs. No independence of the input values is assumed.
* **Section 3 and [Appendix F](../../main.pdf#page=33), constructing the table.** [Unpadded.tensor_prefix](ThinMatmul/UnpaddedPrefix.lean)
  compiles a sparse prefix with zero registers outside the input
  ports. [same_table](ThinMatmul/UnpaddedTable.lean) proves equality
  with the padded table. If the one-factor ratio is at most D and
  2D ≤ exp(γ) when t > 1, [original_inputs](../lean-real/OriginalInputs.lean)
  pays D only once. [scaled_inputs](../lean-real/OriginalScale.lean)
  derives the inequality for D ≤ exp(CΦ) and γ ≥ d/n² from the
  dyadic parameters. The bound holds for arbitrary t.
  [original_windows](../lean-real/OriginalReader.lean) applies it to
  changing windows. For h ≥ n¹², k ≤ n and B ≥ t, the scan work is
  at most 2Bmᵗn²⁶⁵ and at most n¹⁷mᵗ exp(−2q/n²) rows are stored.
  Here m counts the slots before adding spare registers, including
  earlier reservations. `original_packed` proves the packed placement
  passes the initial mask. [Bank.table](ThinMatmul/GroupedRectTable.lean)
  builds a register network. [Combine.selected](ThinMatmul/GroupedRectSelected.lean)
  compiles a selection of the stored rows for at most the input
  scatter plus twice the scan cost. It requires the input wiring and
  an identification of each extra form with a stored value.
  [WindowPath.changing_product](ThinMatmul/WindowResetResult.lean)
  bounds the product of the reader list lengths over three dyadic
  passes by 2^(3163776q) for n ≥ 513. Transform lists are separate.
* **D.3, tensor powers.** [PowerDigits](ThinMatmul/PowerDigits.lean)
  decomposes a powered matrix coordinate into one digit and the
  remaining coordinates. [PoweredPorts](ThinMatmul/PoweredPorts.lean)
  includes zero padding in this decomposition. [PowerIdentity](ThinMatmul/PowerIdentity.lean)
  proves the full coefficient identity on the enlarged matrix.
  [SparsePorts](ThinMatmul/SparsePorts.lean) compiles the two vector
  maps, transposing the decoder. [PowerNetwork](ThinMatmul/PowerNetwork.lean)
  applies each digit in turn. [Seed.prepare](../lean-real/SingleFactor.lean)
  derives the identity with multiplier m^(tE) for common order m and
  sum E of the three clearing exponents.
* **D.3, the stopped list.** F.2 supplies the graded circuit.
  After taking the tensor power, D.3 sets the [cutoff (22)](../../main.pdf#page=37),
  counts changes along a path in [(23)](../../main.pdf#page=37) and bounds saved rows in
  [(24)](../../main.pdf#page=38). For $t>1$ it computes these rows by A.1.
  [GradeLaw](../lean-real/GradeLaw.lean)
  derives both signed moments and the score cap from the independent
  digits and variance of each array. [CacheCost](../lean-real/CacheCost.lean)
  uses the original input size, so padding is paid for once.
  [PathCount](ThinMatmul/PathCount.lean) bounds all paths using the
  charge ∑τ and polynomial step and predecessor bounds.
  [StoppedList](ThinMatmul/StoppedList.lean) assigns each stopped wire
  an entry or a cached row. [BoundedFirst](ThinMatmul/BoundedFirst.lean)
  recovers exactly those rows from the input arrays using the
  [additive packet decoder](ThinMatmul/PlainPacket.lean). [PathBatch](ThinMatmul/PathBatch.lean)
  redistributes the vector wires at a cost of at most three gates per
  expanded term. [Stage.restricted](../lean-real/StoppedInput.lean)
  proves all three costs for that formula.
* **D.3, integer operations.** [PathHeight](../lean-real/PathHeight.lean)
  bounds the number of bits of a path scalar by a quantity linear in t.
  The first network only uses the original edge coefficients.
  [CoordinateBatchHeight](ThinMatmul/CoordinateBatchHeight.lean) projects
  the three networks together. In rank a each product gives a² products
  and each extra form gives a forms. [IntegralPlain](../lean-real/IntegralPlain.lean)
  uses Bézout coefficients only on the decoder, counts the ordinary
  entries once and compiles each scale to additions and subtractions.
  [PlainTransfer](../lean-real/PlainTransfer.lean) retains the saving
  2^(−q/n²) for all q ≥ Φ and constructs one integer list before
  choosing the array count. [IntegralInput](../lean-real/IntegralInput.lean)
  is the shorter arithmetic argument that does not track coefficient
  heights.
* **Paired extension of the lists in E.4, F.2 and D.3.**
  [TiltWideList](../lean-real/TiltWideList.lean) uses one first form for
  every tuple of physical slots in the positive-tilt construction.
  [TiltList](../lean-real/TiltList.lean) bounds the excess row count and
  the cost per array of the first network with the same factor
  2^(2M²q/n + A(Φ + Mq/n)). At zero tilt the extra row count receives
  an additional saving. [FullTransfer](../lean-real/FullTransfer.lean)
  supplies both families with the signed networks.
* **Three runs on the allocated arrays.** [ChainWalk](../lean-real/ChainWalk.lean)
  records occurrences of the groups on the packed path.
  [ChainHistory](../lean-real/ChainHistory.lean) composes the three maps
  once their history sums are given. [ChainMatrix](../lean-real/ChainMatrix.lean)
  supplies the two vector sums for the direct reader. The
  [block construction](#the-block-construction) implements the routed
  reader and its two companion programs on the same splits.
* **Lemma D.4.** [combining_copies](../lean-real/TransferComplete.lean)
  covers every n ≥ 2. It uses [three_step_circuit](../lean-real/FullTransfer.lean)
  for large n. Below the cutoff the proof uses a single vector and
  includes both ceiling errors in the product count.
* **[Appendix D](../../main.pdf#page=26), combining copies.** [vectorPorts](ThinMatmul/GroupedVectorPorts.lean)
  wires an a by b matrix times a vector to d ≥ ab copies. Its three
  costs are ab, b and d. [Combine.transfer](ThinMatmul/GroupedRectCombined.lean)
  allows an arbitrary outer circuit and composes its actual networks
  with a single simultaneous list.
  [Straight.combine_exact](../lean-real/StraightCombine.lean) charges
  R outer products in t = ⌈R/I⌉ batches. Its panel bound counts
  Rxy ordinary forms and at most t e extra forms. All three network
  costs enter the work estimate for the resulting program.
  [ThreeSteps.compose](ThinMatmul/ThreeSteps.lean) gives the three-step
  estimates from local transfers and size comparisons. The signed implementation in
  [StraightProduce](../lean-real/StraightProduce.lean) supplies the
  composition step in [CascadeThree](../lean-real/CascadeThree.lean).
* **Former A.3 (companion Corollary S1.3).** [BoundaryScale](../lean-real/BoundaryScale.lean)
  takes the largest admissible integer n and floors q using the full
  denominator. It proves nq/x → 1 and 1/n ≤ (5 + 2/κ²)(ξ + Δ²).
  [BoundaryUniform](../lean-real/BoundaryUniform.lean) proves a single
  O(Δ² + ξ²) exponent bound for 0 ≤ Δ ≤ 1, allowing direct multiplication
  when the scale is too small. `uniform_program` gives the resulting
  square-input program for a supplied `Wider` witness. The main proof
  supplies the concrete transfer to [TiltBoundary](../lean-real/TiltBoundary.lean).
  [BoundarySharp](../lean-real/BoundarySharp.lean)
  retains the rounded gain M and proves convergence of the normalized
  upper envelope to 1/(2κ²) for ξ = o(Δ) and Δ → 0.
  `SharpBoundary.sharp_scales` verifies the D.4 width and work budgets
  at the selected integers. [BoundarySquare](../lean-real/BoundarySquare.lean)
  proves the two numerical comparisons at (1±η)√(ε/2), including
  any fixed additive bit loss in the lower estimate. `square_program`
  crops a supplied widened D.4 circuit to the desired number of columns.
  The general bilinear rank lower bound remains external.
* **Theorem G.1.** The [paper](../../main.pdf#page=38)
  uses the padding and proportions of Theorem 1.4 for all three reductions. The positive lower bound
  on each gain lets it use the blocks and reservations of E.4.
  Lean derives the fixed-shape bound and the stronger
  companion Theorem 1
  (formerly J.2) from the same [all-dimensions construction](../lean-real/StraightFinal.lean). [Shape](../lean-real/Shape.lean) checks the
  expression for ω, the weights and the square values ω = 9/4 and gᵢ = 4/9.
  [AspectGeometry](../lean-real/AspectGeometry.lean) includes c = 0,
  threshold padding and monotonicity in the longest log dimension.
  [AspectScale](../lean-real/AspectScale.lean) proves the tile width,
  the excess from cutting and ψ(x) ≤ 3 min(ψ(a+b), χ(b)).
  [Aspect.growing](../lean-real/Aspect.lean) chooses a fresh tile on
  each return. Three steps suffice since (5/6)³ < 3/5. The explicit
  hypotheses `Rules` describe direct multiplication, covering by
  tiles, a local reduction and monotonicity of allowed work.
  [Aspect.fixed](../lean-real/AspectRates.lean) derives the fixed-shape
  bound uniformly for sorted exponents with a+b bounded. `long_error`
  checks the vanishing error relative to (log m)/k in the long-side
  example using χ(log m). [CurveItinerary](../lean-real/CurveItinerary.lean)
  proves the gain and financing bounds. [StraightRootsAll](../lean-real/StraightRootsAll.lean)
  handles a different output orientation at each Fourier coordinate.
  [StraightRoute](../lean-real/StraightRoute.lean) turns this data into
  simultaneous integer programs and supplies the local rules.
  [StraightFinal](../lean-real/StraightFinal.lean) quantifies over all
  orderings of the three dimensions. [StraightExamples](../lean-real/StraightExamples.lean)
  specializes the result to square and long products.
* **Theorem 5.3.** [StraightUniversal](../lean-real/StraightUniversal.lean)
  expands a signed program on the basis of its two inputs.
  [StraightMatrix](../lean-real/StraightMatrix.lean) transposes its
  integer maps before the product law is chosen.
  [Cascade.universal_thin](../lean-real/GapUniversal.lean) records the
  evaluation identity and both costs for a thin middle dimension.
* **[Appendix H](../../main.pdf#page=40).** [RamThinShapes](../lean-real/RamThinShapes.lean)
  gives the rounded root dimensions and the grouping width.
  [RamDeadline](../lean-real/RamDeadline.lean) specializes the
  verified execution to rings with additive coordinates, presented
  finite fields and exact signed integers. [RamPolynomial](../lean-real/RamPolynomial.lean)
  computes the generator products by polynomial reduction.
  [RamInteger](../lean-real/RamInteger.lean) uses one centered residue.
  [StraightFlatten](../lean-real/StraightFlatten.lean) bounds all three
  array sizes by the product count. This also pays for reshaping in
  [RamWide](../lean-real/RamWide.lean). [RamBoundary](../lean-real/RamBoundary.lean)
  and [RamCurved](../lean-real/RamCurved.lean) transfer the exponent
  estimates through a fixed tensor power.
* **Scope of uniformity.** [Commission](../lean-real/RamScriptTime.lean)
  gives the execution result for the fixed table and a proof for any
  other implementation serving the same request. The construction
  costs are detailed below.
  The arithmetic upper bounds have no generator premise. The rank
  lower bound used for sharpness is the cited external result, isolated
  as [RankFloor](../lean-real/TiltBoundaryRank.lean).

## Constructing the programs

[IntegerScale.integer_scales](../lean-real/IntegerScaleFinal.lean) computes
the scale request from the three input dimensions. The proof bounds
the integers used by the search, keeps the exact leading area d·f
and obtains one program with both arithmetic estimates.

[BudgetTransfer.three_step_script](../lean-real/FullTransfer.lean) yields
a vector instruction followed by three list substitutions.
[Script.emit](../lean-real/StraightScript.lean) runs those instructions.
The [narrow panel](../lean-real/StraightNarrow.lean) builds the packet
encoder, erasure repairs and scans. [Substitution](../lean-real/StraightProduce.lean)
chooses the panel width, routes the three maps and crops the output.

The [order selection](../lean-real/OrderSupply.lean) scans possible common
multiples. [Extended Euclid](../lean-real/OrderTallies.lean) includes the
division count and the bit lengths before reduction. The
[address compiler](../lean-real/AddressFirst.lean) retains explicit wires
when it composes scan networks. [Source.fuse](../lean-real/StraightPlainSource.lean)
projects the cleared algebra networks and combines them over the integers.

## Word RAM

[WordRAM.charged_times](../lean-real/RamCharged.lean) chooses one finite
table, then chooses the tensor power large enough to pay for the
measured construction passes. These choices precede the input size and
the bound on the field size. For square outer dimensions
[WordRAM.both_charged](../lean-real/RamCharged.lean) uses the same table
and the same power in the two orientations. See
[Metered](../lean-real/RamMetered.lean) for the field, ring and signed
integer statements and [Backend.Spent](../lean-real/RamDebited.lean)
for the exact inequality on the program and the tape.

With one word per field coefficient,
[ResidueLayout.d_one](../lean-real/ResidueLayoutSpace.lean)
bounds the cost by O(N²r) and hence O(N² log N) when the field size
is polynomial in N. [The conversion](../lean-real/ResidueLayoutIO.lean)
packs both inputs, runs the same packed program and reads every output
coefficient. The clock allows 32 word operations per coefficient visit.

### Choosing the small program

[stable_orders](../lean-real/RamOrders.lean) proves that a single table
works at every positive tensor power. [Grid.tables](../lean-real/CatalogTable.lean)
uses the bound d ≤ n⁵ on the base depth. Rounding the aspect to this
grid costs at most 2q bits in each target dimension by
[rebase](../lean-real/CatalogError.lean).
[Flat.finite_catalog](../lean-real/FiniteCatalog.lean) converts the data
to finite tables of integers, ordinals, lists and masks.
[Book.build](../lean-real/FiniteBook.lean) takes the requested power,
stops the first map using rational grades, and projects the programs
to the integers. [step_with](../lean-real/CascadeStep.lean) proves the
bounds on the batch this procedure emits.

There are three substitutions of five integers each. For root sides
a and b, [trials_three](../lean-real/CatalogSearch.lean) bounds the number
of records per triple by (8ab + 1)¹⁵.
[Enumerate.generated](../lean-real/TraceEnumerate.lean) enumerates exactly
these records using bit lengths for the power test.
[Supplier.registered](../lean-real/RamRegistered.lean) proves that the
search on frozen tables returns the exact offered script. The fee
returned by that search counts the depth lookups it actually performs.

### Construction cost

[Machine.fees_bound](../lean-real/TraceBill.lean) bounds the sum of the
following charges by a polynomial in the root area. It charges even
the records that fail a gate budget. Some upper bounds deliberately
count work twice.

* [Lookup](../lean-real/FiniteLookup.lean) accounts for the selected depth
  and the operand sizes in the search.
* [Machine.debits_poly](../lean-real/StraightAlgebraDebit.lean) sums integer
  stopping tests, packet selection, coefficient arithmetic on the
  expanded paths, projection and Bézout combination over every trial.
  [Book.independent](../lean-real/StraightAlgebraDebitSource.lean) shows
  that the fallback address has no effect on the sum.
* [Book.visits](../lean-real/StraightAlgebraBook.lean) counts the three
  networks, including clears. [Frame.compile_bits](../lean-real/RamWireImage.lean)
  recovers the same stage from its four bit streams.
  [Archive.physical_bound](../lean-real/RamWireArchive.lean) bounds setup
  and the cost of a register query.
* [Machine.measured_total](../lean-real/TraceComplete.lean) combines gate
  counts with inspection of the stored programs, panel selection,
  address reads and replication. [Invoice.debit](../lean-real/RamDebited.lean)
  inserts the measured charge for construction and for each query
  made while numbering the tape.

### One degree across gaps

[graded_clock](../lean-real/PowerClock.lean) fixes the tensor power before
the positive gap is given. For each gap it supplies a single source
at all sufficiently large sizes. The source returns a named program
for the rounded root dimensions. Its measured charge, including
installation and calls during tape numbering, has square at most
4ᵗ times the outer area. The time inequality retains the explicit
gap dependence in the paper. The [full charge](../lean-real/ExactSource.lean) adds production of
the tables to [Guarded.totalCharge](../lean-real/PowerTariff.lean).
[WordRAM.generated_clock](../lean-real/RamIntegerSource.lean) runs the
supplier from five integers. A proof certifying the parameters is
erased at execution. The cost bound includes producing the tables
again on each request.

Three details matter for uniformity.

1. A proposed power q is tested against the local area m before
   expanding it. [cheap_iff](../lean-real/GuardedTrials.lean) uses
   n q ≤ ⌊log₂ m⌋. The original bound on q alone allowed very large
   rejected programs. [The guarded search](../lean-real/PowerExact.lean)
   still meets both gate budgets. Across the three stations, the
   [shared tables](../lean-real/GuardedPageShared.lean) retain at most
   6⌊log₂(8ab)⌋ depth entries for root sides a and b. An entry can
   contain many gates.
2. [live_paths](../lean-real/PowerPath.lean) bounds the branches actually
   expanded. Every nonterminal node has a main child, so every call
   belongs to a path to a leaf. At each depth the number of calls
   is at most the number of leaves. For [integer scores](../lean-real/PowerCharge.lean),
   the multiplicity of a digit value controls its denominator via
   [GradeLaw.denominator](../lean-real/GuardedGrade.lean).
   [Clearing denominators](../lean-real/PowerHeight.lean) adds their bit
   lengths. [Projection](../lean-real/PowerProjection.lean) and
   [Bézout combination](../lean-real/PowerComb.lean) have the same
   uniformity in n.
   [Book.charged](../lean-real/StraightSourceDebitProject.lean) also
   counts the original gate lists, including clears, and the integer
   operations used to project every scale coefficient.
3. [An empty bank](../lean-real/CompactBank.lean) can have an arbitrary
   register count even when it performs no arithmetic. Number its
   input names by first occurrence. A name absent from the input
   list reads zero and receives the index just past the list.
   [compact_valid](../lean-real/CompactSeed.lean) preserves the coefficient
   identity. [short_row](../lean-real/CompactPage.lean) bounds every
   retained register bank. [rawNames](../lean-real/RegRender.lean)
   builds a code for each register from tags and finite coordinates.
   [rendered](../lean-real/RegResult.lean) bounds the cost of writing
   those names. [Entry.connect](../lean-real/PowerConnect.lean) uses
   them to match operands through projection, merging and lowering.
   [Entry.joined](../lean-real/PowerJoined.lean) recovers exactly the
   interpreter's frame, with numbered registers. [scanReceipt](../lean-real/PowerActual.lean)
   also charges for generating the original operands. The
   [first network](../lean-real/RawResult.lean) and
   [vector networks](../lean-real/VectorResult.lean) produce the source
   and destination indices. [OperandRun.exact](../lean-real/RawStreams.lean)
   identifies their binary tapes. [Data.receipt](../lean-real/RawTotal.lean)
   counts the setup, probes and traffic for each eligible trial.
   [bit_program](../lean-real/RamWireReplay.lean) checks the resulting
   script. Some passes overlap in what they count.

### One binary string for each fixed gap

[WordRAM.stored_clock](../lean-real/PowerClock.lean) chooses a tensor power
and rate constants before the gap. After the gap is fixed it chooses
one binary string. The string works for every sufficiently large
input size, every allowed inner dimension and every field in the
size range. No additional seed is supplied with an input.

[StoreFields](../lean-real/StoreFields.lean) and [StorePayload](../lean-real/StorePayload.lean)
encode sized lists, rational tests and the complete per-prime programs.
[Stored.restore](../lean-real/StoreImage.lean) recovers the dimensions, rate
and three lists of tables from the bits. [Literal.recover](../lean-real/StoreReader.lean)
then selects exactly the rows that the guarded search would retain.
[Literal.loaded](../lean-real/StoreReplay.lean) proves equality on all
requests, including failed searches. The proof of validity is erased.

The clock accepts **any fixed loading cost**, even on each probe.
This covers copying and decoding the whole string. The proof uses
that the rounded row dimension eventually exceeds that cost.
The starting size can depend on the cost and on the gap. This
argument gives no polynomial bound on the length of the string or
on generating it as the gap changes. The encoding is for finiteness
and exact recovery. It can be extremely inefficient.

### Generating one circuit with both bounds

[WordRAM.ranked_thin](../lean-real/GapRankThin.lean) takes the same five
integers for every sufficiently large N at fixed β. It accepts every
positive integer width at most N^β. The returned circuit works for
every biadditive product and meets the work and product bounds
simultaneously. The degree bounding the search charge is independent
of β. [WordRAM.ranked_source](../lean-real/GapRankSource.lean) gives the
corresponding result on compact intervals of aspect ratios.

For outer area A and scale n the [integer test](../lean-real/GapIntegerRank.lean)
uses a shift by ⌊⌊log₂ A⌋/(4n³)⌋ bits. [The lower estimate](../lean-real/GapIntegerFloor.lean)
and [the two inequalities](../lean-real/GapIntegerBound.lean) show that
the test accepts the guaranteed construction and retains a cubic
saving in the gap. [WordRAM.issued_thin](../lean-real/RankDelivery.lean) adds
the cost of cropping, transposing, numbering wires and emitting the
result. The circuit read from the tape satisfies both gate bounds.
[WordRAM.issued_source](../lean-real/RankDelivery.lean) covers unequal sides.

### Producing the tables

[Guarded.generated_clock](../lean-real/FullClock.lean) starts with integer
dimensions, budgets and a scale. It returns a program and bounds the
sum of the measured construction and search charges by (ab + 2)ᵏ, where
a and b are the outer dimensions. The same k works for all sufficiently
large scales on a fixed compact interval of aspect ratios. The
[scale certificate](../lean-real/FullRequest.lean) consists of propositions
that Lean erases. The program takes no table or reader as input.

The following steps connect the generator to the packed field clock.

1. [TrialStation](../lean-real/TrialStation.lean) constructs the moduli,
   counting failed attempts as well as successful ones.
   [WindowJobs](../lean-real/WindowJobs.lean) assembles the three networks
   for each requested aspect, depth and prime.
2. [SeedToll](../lean-real/SeedToll.lean) accounts for recording and
   replaying the routes. [WindowReceipt](../lean-real/WindowReceipt.lean)
   counts the visits needed to tabulate the rows. [WindowBitReceipt](../lean-real/WindowBitReceipt.lean)
   also charges the bits of each signed coefficient and each numerator
   and denominator of a grade. [FullLedger](../lean-real/FullLedger.lean)
   also includes [the cost of factoring and writing the Y/Z files](../lean-real/ResiduePrice.lean)
   for every retained prime. The sum counts repeated blocks.
3. [Paid.tight_eq](../lean-real/FullShelf.lean) identifies each compact
   record with the corresponding row of a single catalog, independent
   of the outer dimensions. [Scales.correct](../lean-real/FullMachine.lean)
   gives identical answers on every request, including failures.
   [Guarded.uniform_search](../lean-real/PowerExact.lean) uses this catalog
   in the proof of the fixed-gap clock.

A separate [binary format](../lean-real/WindowFullReceipt.lean) includes
the addresses, table lengths, row capacities and masks. It clips each
lower endpoint to the upper endpoint plus one if it exceeds that value. [WindowTrim](../lean-real/WindowTrim.lean) proves that this
preserves both mask tests. Decoding recovers the normalized record
exactly and leaves the rest of the stream untouched.

### Other shapes

[time_uniform and time_sharp](../lean-real/RamBoundary.lean) and
[time_curved](../lean-real/RamCurved.lean) choose one arithmetic program
before the alphabet and word layout. [WideRun](../lean-real/RamWide.lean)
writes and reads the corresponding tape. If construction and a query
cost at most G times the kth power of the small program's work,
a tensor power of at least k+3 pays for both and for the tape
with the stated constant. The audit rejects exhaustive gate search
in all three proofs.

### Computing the coefficients and grades

For an order M and an integral answer with coordinates of absolute
value at most 2ᵗ, compute modulo M·2ᵗ⁺¹+1. Here the inverse of M is
−2ᵗ⁺¹. Reducing after each operation controls every intermediate
value. The final height bound makes the signed representative unique.
[Expr.batch_polynomial](../lean-real/TowerAll.lean) includes factoring M,
forming the structure constants and evaluating a list of expressions.
[ResidueBridge](../lean-real/ResidueBridge.lean) connects this evaluator
to cleared matrix powers and Fourier columns.

* For an X row, [Select.actual](../lean-real/ResidueSelect.lean)
  takes the step, destination and edge number. It computes the
  source and all cleared coordinates, including signs. The
  [batch proof](../lean-real/ResidueSelectBatch.lean) covers repeated
  destinations. The [factor scan](../lean-real/ResidueSelectScan.lean)
  recovers a prime power from a nontrivial width.
  [GradeMeter](../lean-real/GradeMeterRoots.lean) computes the exact
  grade pairs for the initial transforms and short columns from
  compact dimensions and occupancy.
* For Y and Z, [Radix.write_exact](../lean-real/WindowRecordFile.lean)
  computes the signed file of the selected block, including the
  mixed-radix indexing. Decoding returns the prescribed rows and
  leaves any later bits in the stream. [Radix.issued](../lean-real/ResidueTrace.lean)
  applies this to every block on the three runs. The
  [selector](../lean-real/WindowSelectTicket.lean) charges its actual
  branch visits. [WindowSelectWidth](../lean-real/WindowSelectWidth.lean)
  bounds the intermediate sizes, including products before division.
* [HistoryCost.actual](../lean-real/HistoryScheduleActual.lean)
  enumerates the prefix schedules. [Mask.actual](../lean-real/PlaceActual.lean)
  obtains the four inputs to the residue test from the rank history
  and the returned coordinates. [PlaceLimit](../lean-real/PlaceLimit.lean)
  gives a uniform polynomial bound for the integer calculation.

### Charging a generated page

[Paid.records_page](../lean-real/LedgerFull.lean) adds the following costs
for every aspect, retained depth and prime. [Scales.extra_bound](../lean-real/LedgerScales.lean)
sums them over the three scales. The sum enters the same
[search bound](../lean-real/FullMachine.lean) used by the packed clock.

* The [root and column charges](../lean-real/GradeGridPaid.lean) and
  [address calculation](../lean-real/AddressChartAddress.lean) cover grade
  arrays, including the inactive padding. The signed file contains
  the numerators and denominators used by the later comparisons.
* The [wire calculation](../lean-real/PlaceWireTransportLedger.lean)
  accounts for the schedule, passive multiplicities, comparisons
  and the transport of dimensions between blocks. The
  [outer address charge](../lean-real/OuterPaid.lean) reserves a table
  for each visit. [Paid.rowSetup](../lean-real/LedgerRoute.lean) matches
  the charges to the traversed groups in order, including repeated visits.
* The [short transform](../lean-real/ResidueFinishXAll.lean) includes
  the addresses and the final scalar. The [frame calculation](../lean-real/ResidueFinishXFramePaid.lean)
  supplies the surrounding X rows. [ResidueFinishXCRTPaid](../lean-real/ResidueFinishXCRTPaid.lean)
  charges construction of both boundary permutations. The signed Y and Z computations
  use the same prime order as the X calculation.

### One starting size across gaps

In Proposition 5.2, [Uniform.field](../lean-real/UniformField.lean),
[Uniform.ring](../lean-real/UniformRing.lean) and
[Uniform.signed](../lean-real/UniformSigned.lean) choose a starting size,
powers, word length factors and the constant in the rate before
the gap ε. The two phases use different programs.

* With x = log₂ N and P(ε) the penalty in the time bound, the
  [large-size construction](../lean-real/UniformGapOrders.lean) applies
  once x ≥ U P(ε)/ε. It generates the charged three-stage supplier.
* For x ≤ (U+1) P(ε)/ε the
  [general-shape compiler](../lean-real/UniformShapeTime.lean) uses the
  actual middle dimension. The
  [estimate](../lean-real/UniformCost.lean) bounds both the exponent
  loss and log₂ x by a constant times P(ε). This pays even for
  evaluating one field or ring element per word in that range.

The [selector](../lean-real/UniformSwitch.lean) stores one integer per
gap and compares its bits with the binary digits of ⌊log₂ N⌋.
It stops when the first tape ends, so the cost bound is independent
of the length of a longer stored cutoff. The proofs include this
comparison in both phases. Signed evaluation may pad the modulus
to one lane in the packed phase.

### Inputs and outputs on the Word RAM

[Field.generated](../lean-real/FieldProgram.lean) covers the general shape
in Theorem 5.1. A common word length works on every bounded family
whose sum of outer powers is bounded away from zero. The
[integer roots](../lean-real/UniformShapeRoots.lean) recover all three
smaller dimensions. [Field.Run](../lean-real/FieldRoots.lean) includes
the cost of the integer root tests, [the tape and the field table](../lean-real/FieldTape.lean).
[Field.integral](../lean-real/FieldIntegral.lean) computes the word length
by integer division. [Field.Run.program](../lean-real/FieldLaunch.lean)
identifies the image returned by the [launcher](../lean-real/UniformShapeLauncher.lean)
and the price of evaluating it. [UniformShapeProgram](../lean-real/UniformShapeProgram.lean)
does the same for the ring and signed-integer programs.
[Trace.Replay.funded](../lean-real/MeshReplayCost.lean) recovers the
simultaneous circuit from finite lists and bounds the scan cost.
The [instrumented parser](../lean-real/MeshScan.lean) also charges for
discarded records.

[Input.optimal](../lean-real/InputOptimal.lean) gives the packed bound
when the thin dimension comes last and the matching lower bound.
With the first matrix zero, every valid single bit flip changes
the encoded output for a suitable fixed second matrix. A deterministic
[probe tree](../lean-real/InputLast.lean) must inspect every word, even
a partially filled last word.

[Appendix H](../../main.pdf#page=40) uses one centered residue bound for signed integers
and for the real and imaginary components of Gaussian integers.
[Fixed.clock](../lean-real/FixedResult.lean) handles exact real and complex
fixed-point data. The proof implements a Gaussian product by
[four scalar modular products](../lean-real/FixedResidue.lean), combines
the residues and then centers them. The modulus is the least power
of two strictly greater than 4kH² with at least one bit, using any
positive component bound H. [Fixed.precision](../lean-real/FixedExact.lean)
proves the identity over the complex numbers after restoring the
binary points. [Fixed.thin](../lean-real/FixedThin.lean) gives quadratic
time below 1/2 and [Fixed.columns](../lean-real/FixedWide.lean) gives the
uniform estimate above it, including equality.

### Scope of the time bounds

The arithmetic upper bounds have no generator hypothesis.
[ProofAudit](../lean-real/ProofAudit.lean) follows the fixed-gap field clock
to the generated pages, their charges and the three operand generators.
It also checks the integer product test and the universal evaluation
of the returned program.

For general shapes, [MeshRound](../lean-real/MeshRound.lean)
and [MeshSupply](../lean-real/MeshSupply.lean) give the integral data.
[MeshEncode](../lean-real/MeshEncode.lean) proves the instructions
can be read back. [MeshChoose](../lean-real/MeshChoose.lean)
minimizes work over the bounded search and the direct construction.
[MeshBilling](../lean-real/MeshBilling.lean) and
[MeshPolynomial](../lean-real/MeshPolynomial.lean) charge all trials.
[MeshResult](../lean-real/MeshResult.lean) supplies the concrete
charges and the packed time bound. The model counts these specified
operations. A full instruction-level execution of every compiler
helper is outside the model.

## Build audit

[InterfaceAudit](ThinMatmul/InterfaceAudit.lean) and
[ProofAudit](../lean-real/ProofAudit.lean) inspect transitive dependencies,
including private helpers and generated declarations. They allow only
`propext`, `Classical.choice` and `Quot.sound`. A theorem with explicit
hypotheses keeps those hypotheses even when its axiom check passes.
[Core.lean](../audit/Core.lean) and [Real.lean](../audit/Real.lean)
print the statements and their axiom dependencies. See the
[build instructions](README.md#reproduce) to run them.

Run [verify.sh](../verify.sh)
from the [project directory](../README.md) to repeat both builds.

## The block construction

[BudgetTransfer.window_evaluation](../lean-real/LinearConstruction.lean)
constructs the windows and the other two maps for every reserved order.
The proof first specializes the linear grade bound to equal outer
exponents and zero tilt. [TiltRows](../lean-real/TiltRows.lean) carries
the routed construction through the adaptive list estimates.

**One choice of split.** [RouteChoice](../lean-real/RouteChoice.lean) chooses a routed reader
once, before the history is chosen. [cropped_vectors](../lean-real/RouteCompanions.lean)
uses that reader for both companion maps.

**What must agree.** Fix the ranks held by the first map. A row of
the result is specified by an allowed history w and a returned
coordinate y. Place its unit vector at a physical address e(w,y).
The product of the windows on that input must give the coefficient
F(w,y,x) of every parent x. A parent outside the retained rectangle
must have coefficient zero.

| Step | Checked result |
| --- | --- |
| Keep complete digits | [Site.kept_fund](../lean-real/LiveKept.lean) pays for the initial crop and every later rounding loss. [Inventory.replay](../lean-real/LiveReplay.lean) constructs the flow with the required returned dimensions. |
| Partition the block | [chronological](../lean-real/LiveChronology.lean) orders the dyadic windows. [original](../lean-real/LiveSegment.lean) recovers the actual policy. [Shared.change](../lean-real/ChainRouteAxis.lean) tracks which of the two shared coordinates comes first on each root. |
| Control the grade and cost | [law](../lean-real/LiveGrade.lean) proves the digit distribution and variance bound with parameter 4ℓ. [model](../lean-real/LiveModel.lean) checks the duration, common counts and [selected split heights](../lean-real/ChainSplitSelected.lean). |
| Place the histories | [track_injective](../lean-real/LiveJournal.lean) recovers a history from its window records. [arranged](../lean-real/LiveArrange.lean) gives unique intermediate addresses. [comparison](../lean-real/LiveEnd.lean) proves that e is injective in the pair (w,y). |
| Exclude stray coefficients | [covers](../lean-real/LiveSpotsCover.lean) includes every possible predecessor in the address table. [off_rows](../lean-real/RouteCoverage.lean) proves zero outside the table. [realizes_of_coincides](../lean-real/LiveResult.lean) handles the original crop. |
| Verify one job | [play_step](../lean-real/RoutePlay.lean) treats the [fixed first input](../lean-real/ChainRoutePlayHeld.lean) and [both changing cases](../lean-real/RouteTick.lean). These identities include idle roots and both orders of the exchanged coordinates. |
| Compose the jobs | [walk](../lean-real/LiveWalk.lean) uses the same intermediate address on both sides of each join. [crossing](../lean-real/LiveFinish.lean) supplies both endpoint layouts. [execute_all](../lean-real/LiveLoop.lean) composes the windows. [model_of_simulation](../lean-real/LiveCompare.lean) identifies all unit coefficients and verifies support. |

The retained computation uses at most 38ℓ units of grade.
[Parallel.pad](../lean-real/ChainRowTrim.lean) clears the unused rows
in one additional step, so the block fits 39ℓ.
[Tickets.short](../lean-real/ChainCount.lean) bounds the number of
blocks times ℓ by 2r for every group. [ChainBlockBill](../lean-real/ChainBlockBill.lean)
adds the two wires for the whole group.
[construction_of_windows](../lean-real/ChainWindowResult.lean) charges
the column and initial transforms and passes the linear allowance to
the one-factor construction. [symmetric_list](../lean-real/LinearConstruction.lean)
uses it for every sufficiently large n and every q ≥ Φ(n).
