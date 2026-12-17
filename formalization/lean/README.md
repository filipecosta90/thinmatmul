# Lean proofs for thin matrix multiplication

[Theorem 1.1](../lean-real/Theorem11.lean) has a complete Lean proof.
For each real 0 ≤ β < 1/2 the theorem gives λ > 0 and constants W and R.
For **every field** and every integer N ≥ 2, one program multiplies an
N × N matrix by an N × ⌊N^β⌋ matrix and satisfies both bounds

```text
work     ≤ W N²
products ≤ N² (1 + R N^(−λ)).
```

The statement `ThinMatmul.fixed_width` uses Mathlib matrix multiplication.
The constants precede the choice of field. The program carries its
arithmetic work and product counts. Linear maps may reuse earlier
values. The model charges scaling by fixed coefficients and treats
wiring and the choice of constants as free. The proof does not time
circuit generation or execution on a Word RAM.

## Reading the formalization

Start with the [public entry points](../lean-real/Paper.lean) and
[audit overview](../audit/README.md). The [proof map](PROOF-MAP.md) tracks the
correspondence with the manuscript. The complete proof of
`fixed_width` uses the two-block basis, with three ordinary groups
and one exchange label in the mirrored schedule.

* [RankLower](../lean-real/RankLower.lean) proves the N² lower bound
  already for one output column.
* [RealScores.finite_formula](../lean-real/ThinMatmulReal.lean) gives
  the field-uniform formula at each reciprocal tolerance 1/h, h > 2.
* [FixedConstruction](ThinMatmul/FixedConstruction.lean) supplies the
  two mirrored families, the composed maps, the estimates and field
  descent. [ThinMatmulReal](../lean-real/ThinMatmulReal.lean) discharges
  the analytic hypotheses over the reals.
* [FixedExponent](ThinMatmul/FixedExponent.lean) applies the panel
  algorithm to powers of that formula. [Theorem11](../lean-real/Theorem11.lean)
  passes from integer powers to the floor of N^β.

The [paper](../../main.pdf)
uses two labels and a single family of 2d roots. [RunClock](ThinMatmul/RunClockWindow.lean)
constructs the adaptive reader policy and [SingleRunBudget](ThinMatmul/SingleRunBudget.lean)
bounds the cost of the three runs in copies. [WindowResetResult](ThinMatmul/WindowResetResult.lean)
reads histories in changing coordinates. [UnpaddedTable](ThinMatmul/UnpaddedTable.lean)
scans the input before adding spare slots. [PowerDigits.identity](ThinMatmul/PowerIdentity.lean)
checks the three powered legs on individual matrix coordinates.
[StoppedList.Data.coefficient](ThinMatmul/StoppedList.lean) identifies
the expansion with the original product, including zero-padded slots.
[BoundedBank.first](ThinMatmul/BoundedFirst.lean) builds the first
network from the table. [PlainPacket.plain](ThinMatmul/PlainPacket.lean)
recovers each packet by additions and subtractions.

[ShortGrid.square](ThinMatmul/ShortGridSquare.lean) proves both bounds
for the square grid after removing unused keys. The [real scale
calculation](../lean-real/ShortGrouping.lean) derives Theorem 1.1 from
the symmetric integral list estimates.

[GroupedVectorPorts](ThinMatmul/GroupedVectorPorts.lean) supplies the
outer circuit. [GroupedBlock](ThinMatmul/GroupedBlock.lean) packages the
result after cropping, including both costs of the same calculation.
[Straight.combine](../lean-real/StraightCombine.lean) gives a direct
signed implementation. [FullTransfer](../lean-real/FullTransfer.lean)
applies it to the concrete integral lists for all three legs.

[IntegralLayersFourier](ThinMatmul/IntegralLayersFourier.lean) clears
positive and inverse Fourier powers. The sparse layers scale identity
wires too, preserving the allowed predecessors and grade tests.
[CoordinateBatchHeight.projection](ThinMatmul/CoordinateBatchHeight.lean)
projects all three networks to integer coordinates and tracks the
sizes of the coefficients. [MergeBatchHeight.compile](ThinMatmul/MergeBatchHeight.lean)
shares the ordinary entries across lists and replaces every integer scale
by additions and subtractions. [BudgetTransfer.symmetric](../lean-real/SymmetricList.lean)
uses these constructions to prove the symmetric, zero-tilt list estimates
given the one-factor programs of E and F, including their edge bounds.
[ClockReplay](ThinMatmul/ClockReplay.lean) checks the history of every
root and [SingleRunSpare](ThinMatmul/SingleRunSpare.lean) handles copy
rounding. [ThreeRun](../lean-real/ThreeRun.lean) gives the dimensions
and integer rank for one factor independently of sparse execution.
[GroupLoaders](../lean-real/GroupLoaders.lean) combines the three
initial transforms with programs for loading the packed groups.
[ChainBudget](../lean-real/ChainBudget.lean) implements those programs
with polynomial grade allowance.
[LinearConstruction](../lean-real/LinearConstruction.lean) proves
ℓ ∑τᵢ ≤ Cn using the [physical windows](PROOF-MAP.md#the-block-construction).
It gives the symmetric, untilted list in D.3 and a second proof of
Theorem 1.1 over every field.
[PackedRamDyadic](ThinMatmul/PackedRamDyadic.lean) verifies signed
recovery for a supplied scalar program.

## A separate finite bound

**Narrow panels.** Let X have size a × b and Y have size b × m, with
u = min(a,b) positive. If m^262144 ≤ u,
[Narrow.rectangular](ThinMatmul/Narrow.lean) computes every entry of XY
over any commutative ring. It constructs a plan and a positive integer
v+1 > u^(1/262144). For the same plan the work W and product count P satisfy

```text
W ≤ 10^11 ab
P (v+1) ≤ ab (v+1+30).
```

The bound on P is at most ab (1 + 30 u^(-1/262144)), even when m is
much smaller than the allowed width. The constants describe a proof of
existence. They give no evidence of a practical speedup at small sizes.
For two columns, [two_columns](ThinMatmul/TwoColumns.lean) gives
W ≤ 76n² and 2P ≤ 3n² + 33n for every square size n.

## Reproduce

For one clean replay of both projects, run [verify.sh](../verify.sh)
from the [parent directory](../README.md).

Keep `lean/` and [lean-real/](../lean-real/README.md) adjacent.
Both pin Lean 4.35.0-rc2. This directory uses the bundled standard
library. With the pinned toolchain on PATH, run `lake build` here.
To include the real statements, run the second build described in
[lean-real](../lean-real/README.md). A fresh copy of both source trees
without their `.lake/build` directories gives a clean replay.

On Linux x86-64 the local Pixi setup can install elan and the pinned
toolchain without changing your shell profile.

```sh
pixi run --locked bootstrap
LEAN_NUM_THREADS=4 pixi run --locked build
```

For the discrete statements, save the following in a file and run
`lake env lean <file>` from this directory.

```lean
import ThinMatmul
#check ThinMatmul.Narrow.rectangular
#check ThinMatmul.MultiState.realize
#check ThinMatmul.FixedConstruction.fixed_exponent
#print ThinMatmul.FixedExponent.Lemma31
#print axioms ThinMatmul.FixedConstruction.fixed_exponent
```

[InterfaceAudit](ThinMatmul/InterfaceAudit.lean) inspects every declaration
from the imported project modules, including private helpers, examples
and generated definitions. The build fails on any transitive axiom outside
`propext`, `Classical.choice` and `Quot.sound`. An explicit premise
such as `Supply` is an input of the theorem and will not appear in
`#print axioms`. Inspect the statement as well.
