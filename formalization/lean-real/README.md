# Real statements for thin matrix multiplication

[Paper.lean](Paper.lean) imports the public results and states the
rounded-down specialization of the threshold bound.
Start with [Theorem11.lean](Theorem11.lean) for Theorem 1.1 over
an arbitrary Mathlib field, stated with ordinary matrices, real powers
and a natural-number floor. [RankLower.lean](RankLower.lean) proves
the lower bound for one column. [OneGridFinal](OneGridFinal.lean)
gives the short list of Lemma 3.2.

This project imports the [discrete proof](../lean/README.md) by relative
path and pins Mathlib in `lake-manifest.json`. Keep the two directories
side by side. With elan installed and Lean 4.35.0-rc2 available, run the
following from `lean-real/`. The first command fetches the compiled
Mathlib dependencies. Lake builds the local proofs from source.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u)
LEAN_NUM_THREADS=4 lake build
```

If the toolchain was installed with the core project's Pixi task, first
run `export ELAN_HOME="$(cd ../lean && pwd)/.elan"` and
`export PATH="$ELAN_HOME/bin:$PATH"` in this shell.

[ProofAudit](ProofAudit.lean) rejects any transitive axiom other than
`propext`, `Classical.choice` and `Quot.sound`. To inspect exact types,
save the following as a Lean file and run `lake env lean <file>`.

```lean
import ProofAudit
#check ThinMatmul.Cascade.below_threshold
#check ThinMatmul.Cascade.universal_thin
#check ThinMatmul.Cascade.Transfer.uniform
#check ThinMatmul.Cascade.Transfer.sharp
#check ThinMatmul.BudgetTransfer.three_step_circuit
#check ThinMatmul.Aspect.fixed_shapes
#check ThinMatmul.Aspect.growing_shapes
#check ThinMatmul.IntegerScale.integer_scales
#check ThinMatmul.BudgetTransfer.three_step_script
#check ThinMatmul.Cascade.Compile.Guarded.uniform_search
#check ThinMatmul.WordRAM.graded_clock
#check ThinMatmul.WordRAM.stored_clock
#check ThinMatmul.WordRAM.Literal.loaded
#check ThinMatmul.Cascade.Compile.Guarded.seeded
#check ThinMatmul.BudgetTransfer.Flat.Entry.joined
#check ThinMatmul.WordRAM.charged_times
#check ThinMatmul.WordRAM.both_charged
#check ThinMatmul.WordRAM.script_times
#check ThinMatmul.WordRAM.Last.script_times
#check ThinMatmul.WordRAM.ring_deadline
#check ThinMatmul.WordRAM.monic_deadline
#check ThinMatmul.WordRAM.signed_deadline
#check ThinMatmul.fixed_width
#check ThinMatmul.RealScores.finite_formula
#check ThinMatmul.OneGrid.finite_list
#check ThinMatmul.Border.Tail.Toss.Root.failure
#check ThinMatmul.Border.Tail.Toss.Root.exact_reward
#check ThinMatmul.Border.Occupancy.multi_lower
#check ThinMatmul.Border.Occupancy.multi_tail
#check ThinMatmul.Border.Grow.supply
#check ThinMatmul.Border.Grow.deficit_width
#check ThinMatmul.Border.Grow.power_deficit
#check ThinMatmul.Border.Grow.extra_width
#check ThinMatmul.Border.Grow.border_threshold
#check ThinMatmul.Border.Grow.border_square
#check ThinMatmul.Border.Grow.border_floor_bound
#check ThinMatmul.Border.Grow.error_tendsto
#check ThinMatmul.Border.all_shapes
#check ThinMatmul.Border.columns_ceil
#check ThinMatmul.square_rank_lower
#check ThinMatmul.BudgetTransfer.Seed.prepare
#check ThinMatmul.BudgetTransfer.Seed.source
#check ThinMatmul.BudgetTransfer.three_runs
#check ThinMatmul.BudgetTransfer.Packed.order_loss
#check ThinMatmul.BudgetTransfer.polynomial_construction
#print ThinMatmul.BudgetTransfer.ConstructionAt
#print ThinMatmul.BudgetTransfer.WindowEvaluation
#print ThinMatmul.ChainRows.Prefix.Machine.Space.Model
#check ThinMatmul.BudgetTransfer.construction_of_windows
#check ThinMatmul.LiveChart.Ticket.play_step
#check ThinMatmul.LiveChart.Front.crossing
#check ThinMatmul.BudgetTransfer.window_evaluation
#check ThinMatmul.BudgetTransfer.linear_construction
#check ThinMatmul.BudgetTransfer.symmetric_list
#check ThinMatmul.BudgetTransfer.three_run_short
#check ThinMatmul.BudgetTransfer.three_run_fixed
#print ThinMatmul.BudgetTransfer.GroupEvaluation
#print ThinMatmul.BudgetTransfer.Packed.Loaders
#check ThinMatmul.BudgetTransfer.construction_of_groups
#print ThinMatmul.BudgetTransfer.Construction
#check ThinMatmul.BudgetTransfer.symmetric
#check ThinMatmul.BudgetTransfer.symmetric_fixed
#check ThinMatmul.ShortListScale.short_list
#check ThinMatmul.ShortGrouping.fixed_width
#check ThinMatmul.SharpGains.three_runs
#check ThinMatmul.SharpBoundary.sharp_scales
#check ThinMatmul.SharpBoundary.uniform_program
#check ThinMatmul.SharpBoundary.square_program
#check ThinMatmul.Aspect.growing
#check ThinMatmul.Aspect.fixed
#check ThinMatmul.SmoothOrders.schedule_orders
#check ThinMatmul.ReaderPolicy.DyadicBlock.Budget.original_packed
#print axioms ThinMatmul.fixed_width
```

[TraceGains](TraceGains.lean) and [RunTicket](RunTicket.lean) give
the three dot sizes for equal outer exponents and zero tilt.
[ThreeRun](ThreeRun.lean) uses [IntegralRank](IntegralRank.lean) to
obtain an integer rank bound for one factor. [PackedRows](PackedRows.lean)
specifies the three sparse maps and [SingleFactor](SingleFactor.lean)
proves the coefficient identity for powers.
[ChainBudget](ChainBudget.lean) proves a polynomial grade allowance.
[LinearConstruction](LinearConstruction.lean) proves
`ConstructionAt (fun n C => C*n)` for the same one-factor specification.
The parameter bounds ℓ times the sum of the grade parameters.
[LiveFinish](LiveFinish.lean) matches every job to the physical rows
of a window. [LiveEnd](LiveEnd.lean) joins the windows on one block.
[RouteChoice](RouteChoice.lean) chooses the same split for all maps.
The resulting `window_evaluation` supplies the local condition in
[ChainWindowResult](ChainWindowResult.lean). See the
[block construction](../lean/PROOF-MAP.md#the-block-construction).
[GradeLaw](GradeLaw.lean) turns independent grade digits with bounded
variance into scan estimates. [StoppedInput](StoppedInput.lean)
builds a list and its three networks. [PlainInput](PlainInput.lean)
checks the coefficient bounds of those networks before projection,
and [PlainTransfer](PlainTransfer.lean) charges the integer gates after
projection and merging. [ShortListScale](ShortListScale.lean) and
[ShortGrouping](ShortGrouping.lean) take the result through Section 3.
The [arithmetic variant](IntegralInput.lean) dispenses with edge bit bounds.

[TiltList](TiltList.lean) carries the two list bounds through integer
projection. [FullTransfer](FullTransfer.lean) instantiates the three-step
circuit with those lists. The [below-threshold](GapCircuit.lean) and
[boundary](TiltBoundary.lean) results specialize it to actual dimensions.
[CurveItinerary](CurveItinerary.lean) constructs the three runs needed
for general shapes. [StraightPack](StraightPack.lean) and
[StraightRoute](StraightRoute.lean) realize the local reduction used by
[the final shape theorems](StraightFinal.lean).

[RamDeadline](RamDeadline.lean) accounts for packed computation,
including table construction and a separate charge for the template.
[CatalogFixed](CatalogFixed.lean) gives one supplier at a fixed gap.
[RamScriptTime](RamScriptTime.lean) and [RamScriptLast](RamScriptLast.lean)
use it at all sufficiently large sizes. [RamCharged](RamCharged.lean)
chooses the power after the table and charges the measured passes
for both layouts. [PowerClock](PowerClock.lean) chooses a single tensor
power before the gap and charges the guarded construction passes.
[FullClock](FullClock.lean) combines the measured costs of generating
the tables and running the guarded search. [PowerExact](PowerExact.lean)
keeps the preparation charge in the packed field clock.
[LedgerFull](LedgerFull.lean) sums the page charges. [RamIntegerSource](RamIntegerSource.lean)
produces the program from five integers. [GapRankThin](GapRankThin.lean)
uses an integer product budget and proves both gate bounds on the
same generated program.
[StoreReplay](StoreReplay.lean) reads a single bit string for all
sizes at fixed gap. The clock absorbs any fixed decoding cost.
[MeshChoose](MeshChoose.lean) builds the circuit for general shapes
from its dimensions. [MeshResult](MeshResult.lean) charges its
construction and all tape queries. See the [scope of the time
bounds](../lean/PROOF-MAP.md#scope-of-the-time-bounds).

[GrowResult](GrowResult.lean) gives Theorem 1.3 over every field with
all three dimensions rounded up. For $x=\log_2 N$ the bound is
$(2+C\log_2^3(2+x)/\sqrt{x})N^2$. The same file covers every width
through $\lceil\sqrt N\rceil$. [Paper](Paper.lean) gives the explicit
floor specialization. [TossRootTiny](TossRootTiny.lean) proves the
joint estimate of Lemma C.2 and [TossRootExact](TossRootExact.lean)
fixes targets for a specified bounded reward.
[GrowInduct](GrowInduct.lean) applies this choice at each entry.
[Grow.supply](GrowBase.lean) fixes the root lengths before the width
test, aspect ratio and field. In that statement $y=\log_2 N$ and $x$
controls the precision. [GrowBelow](GrowBelow.lean) uses the
[lower tail](OcLowerTail.lean) for both deficit estimates on page 23.
The first takes $x=y$. The second takes $x=y^{a+1}$ to bound the
extra fraction of terms by $128/y^a$ for each fixed $a\ge1$.
[Grow.extra_width](GrowResult.lean) uses [OcMulti](OcMulti.lean) for
the additional columns. See the
[proof map](../lean/PROOF-MAP.md#border-rank-and-the-separate-transition-note)
for the finite laws and the schedules.
[BorderComplete](BorderComplete.lean) gives Theorem 1.4 for sorted
dimensions and its square specialization. [BorderColumnsCeil](BorderColumnsCeil.lean)
uses the paper’s default upward rounding for the wider columns in the abstract.

[Panel](Panel.lean) gives the real threshold for Lemma 2.2.
[ScanGeneral](ScanGeneral.lean) proves Lemma A.1 for different factors,
including polynomial coefficients. [Scans](Scans.lean) proves Lemma A.2
and the repeated-factor bounds in Lemma 2 of the finite formula companion.
[GroupedWidth](GroupedWidth.lean) proves the quantitative width estimate for one outer vector.
[Shape](Shape.lean) checks the shape parameters, dimension rounding and
mesh estimates. Its `omega_through_threshold` and `normalized_work`
justify the notation in the first two general-shape cases of the
abstract for the paper’s piecewise formula. [SmoothOrders](SmoothOrders.lean) and
[PaddedTransforms](PaddedTransforms.lean) construct the common algebra
for the padded Fourier transforms. [IntegralReservations](IntegralReservations.lean)
fixes the number of copies before choosing a transform order and
bounds the Bézout coefficients. [IntegralAlgebra](IntegralAlgebra.lean)
uses a tower of monic prime-power quotients over the integers with
explicit free coordinates and an injective map to the localization.
[IntegralHeight](IntegralHeight.lean) bounds coordinate growth and
[PathHeight](PathHeight.lean) bounds the scalars on stopped paths.
[IntegralPlain](IntegralPlain.lean) assembles the coordinate projections
and the weighted sum of the lists.
[OrderDigits](OrderDigits.lean) counts the nontrivial factors of each
order. [OrderVolume](OrderVolume.lean) sums these counts over the
three runs. [OrderSupply](OrderSupply.lean) derives the largest length,
number of distinct lengths and common-order bound from those runs.
[OriginalScale](OriginalScale.lean) controls the effect
of padding on a prefix. [OriginalReader](OriginalReader.lean) checks
the unpadded scan and packed placement for one reader block,
allowing changes of coordinates between windows.
The signed integer proof uses the
[power-of-two modulus](../lean/ThinMatmul/PackedRamDyadic.lean). See the [proof map](../lean/PROOF-MAP.md)
for the scope of these results.
