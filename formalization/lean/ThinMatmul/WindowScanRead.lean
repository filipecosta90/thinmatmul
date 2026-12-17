import ThinMatmul.WindowScanBudget

/-!
# Expanding from the generated table

A single table serves every output and every array. The reference
cache of prefix values appears only in the proof. Evaluation reads
an input slot at depth zero and a stored value at every other depth.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer WeightedScan GradedMoments
open WindowPower (Tuple Table liftMap power checked cacheSlots)
open WindowShear (Cells)
open GradedExpansion (Plan)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {N d b k t B : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)
    (bias : Bias A) (h : Nat) (c : w.Packets A t) (X : Fin B → w.Input h t)
local instance (h : Nat) (l : List (Reader K N)) : DecidableEq (Cells h (roots l)) :=
  cellEq h l

abbrev Address (h t : Nat) := Tuple (Cells (h+1) (roots w.readers)) t
abbrev Data (h B : Nat) := Table (Cells (h+1) (roots w.readers)) K B

def paths (t : Nat) (z : w.Address h t) :=
  let fs := w.setup.steps w.cuts bias h w.hn
  let bs := w.setup.intervals w.cuts bias h w.hn w.hk
  (checked fs bs t (gap A N (2*d)) N).expand fs.length z

def fromTable (data : w.Data h B) (i : Fin B) (z : w.Address h t) (y : K) :=
  Plan.sumOn (w.paths bias h t z) fun a =>
    Table.read data (w.entrance h X i) i a.depth a.slot * (a.coeff * y)

theorem table_size (E : Exponential A) (localExp : LocalBounds E) :
    let γ := gap A N (2*d)
    let count := (24*d+12)*(parts k w.bands).length + d*slots b w.bands + 1
    ((w.fill bias h c X).length:A) ≤ (count:A)*2*((w.ports h).size:A)^t*E.e (-(2*(t:A)*γ)) := by
  rw [fill,Table.size]
  exact w.storage bias h t E localExp

theorem term_bound (t : Nat) (z : w.Address h t) :
    let j := (12*d+2)*(parts k w.bands).length + d*slots b w.bands
    (w.paths bias h t z).length ≤ 2^t * (2*(j*(N^5*N^192))+1)^
      (t+ScanCost.cutoff (6*t*(2*d)*(2*k+16*(parts k w.bands).length)) N) := by
  dsimp only
  rw [← w.depth bias h]
  exact (w.short_list bias h t z).1

theorem read_value (i : Fin B) (z : w.Address h t) (y : K) :
    w.fromTable bias h X (w.fill bias h c X) i z y = w.target h (X i) z * y := by
  have hn := Nat.lt_of_lt_of_le (by decide : 0 < 2) w.hn
  have hr := Std.lt_of_lt_of_le (Window.Split.gap_pos (A := A) hn w.twice_pos)
    (Stage.cap_large w.readers hn w.twice_pos)
  have cap := Stage.score_cap bias h w.hn w.cuts.stages w.hk w.twice_pos
  obtain ⟨_,hit,eq⟩ := w.short_list bias h t z
  refine Eq.trans ?_ (eq (X i) y)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have read := Table.read_eq (w.setup.steps w.cuts bias h w.hn)
    (w.setup.intervals w.cuts bias h w.hn w.hk) (w.ports h) (slots_distinct _ _) N c
    (w.entrance h X) hr cap i _ _ (hit a ha)
  exact congrArg (fun x => x * (a.coeff * y)) read

theorem read_all :
    let data := w.fill bias h c X
    (fun i z => w.fromTable bias h X data i z 1) = fun i => w.target h (X i) := by
  funext i z
  exact (w.read_value bias h c X i z 1).trans (Semiring.mul_one _)

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
