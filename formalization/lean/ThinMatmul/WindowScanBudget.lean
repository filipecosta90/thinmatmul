import ThinMatmul.WindowAddresses
import ThinMatmul.WindowScore
import ThinMatmul.ReaderPolicyBudget

/-!
# Arithmetic cost of generating all stored values in a dyadic block

We take both possible outputs into account, so the variance parameter
is 2d. The packet cap is a positive integer multiple of the gap.
The factor cancels in the scan estimate, giving an integer bound on
the actual arithmetic count. No small-mass hypothesis is needed for
tensor power one.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer WeightedScan GradedMoments
open WindowPower (Tuple Table liftMap power)
open WindowShear (Cells)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {N d b k t B : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)

abbrev ports (h : Nat) := WindowShear.slots (h+1) (roots w.readers)
abbrev Input (h t : Nat) := Tuple (Cells h (roots w.readers)) t → K
abbrev Packets (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] (t : Nat) :=
  Code K (gap A N (2*d)) ((Stage.scoreFactor w.readers:A)*gap A N (2*d)) t

include w in
theorem twice_pos : 0 < 2*d := Nat.mul_pos (by decide) w.hd

theorem packets (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (ht : 0 < t) : Nonempty (w.Packets A t) :=
  construct (Window.Split.gap_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn) w.twice_pos)
    (Stage.cap_large _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn) w.twice_pos) ht

def entrance (h : Nat) (X : Fin B → w.Input h t) (i : Fin B) : w.Input (h+1) t :=
  liftMap (Stage.padAll h w.readers) t (w.setup.mask h t (X i))

def target (h : Nat) (x : w.Input h t) : w.Input (h+1) t :=
  liftMap (Stage.padAll h w.readers) t
    (power (SpareCopies.perCopy h (Stage.axis w.readers) w.setup.summed) t x)

variable (bias : Bias A) (h : Nat) (c : w.Packets A t)
local instance (h : Nat) (l : List (Reader K N)) : DecidableEq (Cells h (roots l)) :=
  cellEq h l

def fill (X : Fin B → w.Input h t) :=
  Table.fill (w.setup.steps w.cuts bias h w.hn)
    (w.setup.intervals w.cuts bias h w.hn w.hk) (w.ports h)
    (slots_distinct _ _) N c (w.entrance h X)

def cost (B : Nat) :=
  Table.cost (w.setup.steps w.cuts bias h w.hn) (w.ports h)
    (slots_distinct _ _) N c B (w.setup.intervals w.cuts bias h w.hn w.hk)

omit [DecidableLE A] in
theorem moments (E : Exponential A) (localExp : LocalBounds E) :
    WindowPower.Moments (w.setup.intervals w.cuts bias h w.hn w.hk)
      (w.ports h) (gap A N (2*d)) N E := by
  have few : w.readers.length ≤ 2*(2*d) := by rw [w.size]; omega
  have laws := Stage.laws bias h w.hn w.cuts.stages w.hk w.bands.reverse
    (by rw [List.length_reverse]; exact w.short) w.same w.setup.flat few
  have pos := Window.Split.gap_pos (A := A) (Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn) w.twice_pos
  exact fun a ha => signed_moment E localExp (Std.le_of_lt pos) (laws a ha)

omit [DecidableLE A] in
theorem cancel_gap {u v r : Nat} {g : A} (pos : 0 < g)
    (bound : (u:A)*g ≤ (v:A)*((r:A)*g)) : u ≤ v*r := by
  apply OrderedRing.le_of_natCast_le_natCast (R := A)
  rw [Semiring.natCast_mul]
  apply Classical.byContradiction
  intro h
  have less := OrderedRing.mul_lt_mul_of_pos_right (show (v:A)*(r:A) < (u:A) by grind) pos
  rw [Semiring.mul_assoc] at less
  grind

theorem cost_bound (E : Exponential A) (localExp : LocalBounds E)
    (ht : 0 < t) (large : 1 < t → N^2 ≤ 2*d) (many : t ≤ B) :
    let j := (12*d+2)*(parts k w.bands).length + d*slots b w.bands
    let tests := (24*d+12)*(parts k w.bands).length + d*slots b w.bands + 1
    w.cost bias h c B ≤ tests * Table.allowance (N^5*N^192) j (w.ports h).size t B *
      (N*(d*slots b w.bands+2*d)+1) := by
  have hn : 0 < N := Nat.lt_of_lt_of_le (by decide) w.hn
  have pos := Window.Split.gap_pos (A := A) hn w.twice_pos
  have small (m : Nat) (gt : 1 < t) : (m:A)*E.e (-gap A N (2*d))*2 ≤ (m:A) :=
    WindowScore.few E localExp (WindowScore.gap_large hn (large gt)) m t gt
  have est := Table.cost_bound (w.setup.steps w.cuts bias h w.hn) (w.ports h)
    (slots_distinct _ _) N c B E pos (Stage.cap_large _ hn w.twice_pos) ht
    (small _) many _ (w.moments bias h E localExp)
  have nat := cancel_gap pos est
  rw [w.boundaries,w.depth] at nat
  unfold Stage.scoreFactor at nat
  have eq : N*(d*slots b w.bands+2*d)+1 = Stage.scoreFactor w.readers := by
    unfold Stage.scoreFactor
    rw [w.actions,w.size]
  rw [eq]
  exact nat

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
