# How to check the formalization

Run [verify.sh](../verify.sh) from the project directory. It builds
fresh copies of the local sources and runs [Core.lean](Core.lean) and
[Real.lean](Real.lean). The scripts print selected statements and their
axiom dependencies. The two project audits also check declarations
that have no separate print command here.

The [index](claims.tsv) records the statements in the two base projects.
For the proofs following Section 3 and Appendix C, run
[`./section-three/verify.sh`](../section-three/verify.sh) from the project
directory. Its [audit](../section-three/SectionThree.lean) checks the proof
dependencies of Theorems 1.1, 1.3 and 1.4, including the one-root seed,
repeated halving and the Poisson count match. The [guide](../section-three/README.md)
gives the corresponding Lean names.

## Checking the paper’s claim

In [Theorem11.lean](../lean-real/Theorem11.lean), read
`ThinMatmul.fixed_width`. The order of its quantifiers matters.

1. Fix β with 0 ≤ β < 1/2. Lean chooses the positive saving and the
   constants in both estimates.
2. Choose any field K and any integer N ≥ 2. Lean produces one program C.
3. On every input of the stated dimensions, C returns the Mathlib
   product. The work and product estimates refer to this same C.

[ProofAudit](../lean-real/ProofAudit.lean) checks that this proof
uses the two-block split for both reader maps. Three labels separate
the ordinary channels for the mirrored schedule. One handles exchange.
[Paper.lean](../lean-real/Paper.lean) imports the public results. [BudgetTransfer.three_runs](../lean-real/ThreeRun.lean)
bounds the dimensions, rank and padded slot count for the same
integer formula. It takes C ≥ 184801 and covers every sufficiently
large n and every d from Φ to n⁵.
For the full symmetric, untilted list, start with
[LinearConstruction](../lean-real/LinearConstruction.lean). Check that
`window_evaluation`, `linear_construction` and `symmetric_list` have no
input hypotheses. Unfold `Construction`, `ConstructionAt` and `Seed.weight`
to see the bound ℓ ∑τᵢ ≤ Cn. In [PlainCosts](../lean-real/PlainLimits.lean)
the networks must work for every admissible batch size.

[LiveFinish](../lean-real/LiveFinish.lean) proves the step at every
physical row. [LiveEnd](../lean-real/LiveEnd.lean) treats each history
and [RouteChoice](../lean-real/RouteChoice.lean) supplies the two companion
maps for the same reader. [ProofAudit](../lean-real/ProofAudit.lean)
follows the proof of `three_run_fixed` through the window and list lemmas.
It rejects dependencies on either `ThinMatmul.fixed_width` or
`BudgetTransfer.polynomial_construction`. The latter allows ℓ ∑τᵢ ≤ n^C.

The audit also follows `Cascade.universal_thin` through
[the quantitative construction](../lean-real/FullTransfer.lean) to the
routed windows, signed composition and transposition. For
[general shapes](../lean-real/StraightFinal.lean), both the proof of Theorem G.1 and the companion result
must reach the common construction, actual itinerary, mixed Fourier
programs and simultaneous integer networks. For packed evaluation
the audit checks the root bound, program extraction and amplification.
It also requires both [charged results](../lean-real/RamCharged.lean) to use
the fixed supplier, lookup costs, powered data, stored register bounds
and concrete charges. The proof rejects any dependency of those
results on exhaustive gate search. The proof of
[graded_clock](../lean-real/PowerClock.lean) must also reach the guarded
search, the bound on shared table depth, the path counts, the score
denominator bound and the polynomial estimate for the charged passes.
It checks that the three operand generators, compact banks, register
names, wiring and numbering all occur in that proof. The same check
requires [generated_clock](../lean-real/FullClock.lean) and the equality
of fresh and stored pages. The audit follows the generated search to
the order sweep, route charges and signed records. In particular it
requires [the selector count](../lean-real/WindowSelectBound.lean),
[exact local files](../lean-real/WindowRecordFile.lean) and
[their total per prime](../lean-real/ResiduePaid.lean). The clock must also use
[Literal.loaded](../lean-real/StoreReplay.lean) and its proof of
exact recovery from a single bit string for each fixed gap. The
three general-shape clocks must compile the supplied arithmetic
program directly. The additional check of [seeded](../lean-real/SeedMeter.lean)
follows the integer headers and order probes.
A dependency check establishes which proof terms were used.
It cannot bound the runtime of program extraction.
[claims.tsv](claims.tsv) gives the scope of each manuscript label.
The [proof map](../lean/PROOF-MAP.md) explains the dependencies.

The positive-tilt [boundary clock](../lean-real/TiltResult.lean)
must reach the three-station generator, both kinds of prime readers,
the orientation table, the rejected-trial bound and the charged tape
execution. The generated general-shape clock must use the bounded
search, the integer decoder and the tape costs.

## Checking border rank

For [Theorem 1.3](../section-three/SectionThreeThreshold.lean), compare
`Border.Grow.narrow_border_threshold` with `narrow_border_square` and the
[rounded-down specialization](../lean-real/Paper.lean). The first
quantifies over compact aspect intervals before choosing the constant.
All three use $\log_2^3(2+x)/\sqrt{x}$ for $x=\log_2 N$.
[Grow.error_tendsto](../lean-real/GrowSharpCost.lean) proves the limit.

Read [Root.Pass](../lean-real/TossRoot.lean) before checking
[Root.failure](../lean-real/TossRootTiny.lean) for Lemma C.2.
The deviations, corrected gain and every prefix bound must hold on
the same event. [Root.exact_reward](../lean-real/TossRootExact.lean)
fixes targets after the reward function is specified.
[Steer.induct_large](../section-three/SectionThreeSteerInduct.lean) applies this bound after the first root
with the remaining probability of success as reward. Check the order of choices in
[Half.supply](../section-three/SectionThreeThreshold.lean) and [Grow.Window](../lean-real/GrowTopDef.lean).
The root lengths are uniform across the width tests. The targets can
depend on the entering shape and the requested width.
[GrowBelow](../lean-real/GrowBelow.lean) applies the
[lower tail estimate](../lean-real/OcLowerTail.lean) to the two deficit
bounds. [Grow.extra_width](../lean-real/GrowResult.lean) uses the
[occupation estimate](../lean-real/OcMulti.lean) and
[row count](../lean-real/GrowTop.lean) to pay the leading 2 just once.

For [Theorem 1.4](../section-three/SectionThreePoissonFinal.lean),
the audit requires [exchangeability](../section-three/SectionThreeExchange.lean),
the [count match](../section-three/SectionThreePoissonMatch.lean) and
the [step comparison](../section-three/SectionThreeCoupling.lean). See the [proof map](../lean/PROOF-MAP.md#border-rank-and-the-separate-transition-note)
for both schedules and the scope of the estimates.

## Reading the checks

[InterfaceAudit](../lean/ThinMatmul/InterfaceAudit.lean) checks the
core modules. [ProofAudit](../lean-real/ProofAudit.lean) checks the
Mathlib-facing modules. Both follow dependencies transitively and
accept only `propext`, `Classical.choice` and `Quot.sound`. This
checks what was used to prove each statement. Hypotheses in the
statement still have to be met when applying the result.

## Checking the fixed supplier

In [script_times](../lean-real/RamScriptTime.lean) the supplier is
chosen before N. In `Commission`, read `served` for success of the
search, `actual` for the packed calculation using that supplier, and
`provision` for the same calculation using any valid replacement.
[ProofAudit](../lean-real/ProofAudit.lean) follows both layouts to the
powered seeds and the computed batch and checks that neither depends
on exhaustive circuit search. [WordRAM.generated_clock](../lean-real/RamIntegerSource.lean) includes
the cost of producing the three tables on every invocation.
[WordRAM.ranked_thin](../lean-real/GapRankThin.lean) requires the
integer product test, reorientation and universal evaluation on
the very same witness. The [proof map](../lean/PROOF-MAP.md#construction-cost)
lists the measured parts.
