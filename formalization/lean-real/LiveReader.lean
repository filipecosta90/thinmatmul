import LiveDots
import ThinMatmul.ReaderPolicyRoomData

/-! The active run may have an odd number of roots. Reserve every
position of the two-output clock, regardless of the chosen history.
Permutation of those positions changes neither the digit product nor the
required widths. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section
variable {μ : ℕ} {plain : Bool}

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}
open ReaderPolicy.DyadicBlock
open BlockVariance.Reader (moves roots)
open ReaderResidue (Shape)
variable {K : Type} [Lean.Grind.CommRing K] {T : Trace s n μ}

theorem ordered (K : Type) [Lean.Grind.CommRing K]
    (b : ℕ) (ls : List ℕ) (hn : 2 ≤ n) (hr : 2^b ≤ n)
    (ps : List (Shape n)) :
    (moves (Dual.make K b ls hn hr ps)).Perm (blockMoves ps.length b ls) := by
  have eq : moves (Dual.make K b ls hn hr ps) =
      (List.replicate ps.length (Dual.perRoot b ls)).flatten := by
    rw [moves,Dual.make,List.flatMap_map]
    change (ps.flatMap (fun _ => (Dual.alphabet b ls hr).moves)) = _
    rw [List.flatMap_def,List.map_const',Dual.chronological]
  rw [eq]
  refine (ReaderPolicy.DyadicBlock.transpose _ _).trans ?_
  rw [Dual.perRoot,List.flatMap_assoc]
  simp only [List.flatMap_replicate,List.flatten_replicate_replicate]
  exact ReaderPolicy.DyadicBlock.by_batch _ _ _

theorem labels (l : List (BlockVariance.Reader K n)) :
    (WindowShear.allLabels (roots l)).size = (tuples (moves l)).size := by
  have e := congrArg List.length (BlockVariance.Reader.order l)
  rw [List.length_map] at e
  exact e

theorem reverse_moves (s n : ℕ) (ls : List ℕ) :
    (blockMoves s (level n) ls.reverse).Perm (blockMoves s (level n) ls) :=
  (List.reverse_perm _).flatMap_right _

theorem tuple_perm {xs ys : List Move} (e : xs.Perm ys) :
    (tuples xs).size = (tuples ys).size := by
  rw [BlockVariance.tuples_size,BlockVariance.tuples_size]
  exact (e.map _).prod_eq

def readerCost (l : List (BlockVariance.Reader K n)) (ls : List ℕ) :=
  (WindowShear.allLabels (roots l)).size * (n^92)^(2*l.length*(parts (ell n) ls).length)

theorem reader_cost (K : Type) [Lean.Grind.CommRing K] (ls : List ℕ)
    (hn : 2 ≤ n) (hr : 2^level n ≤ n) (ps : List (Shape n)) :
    readerCost (Dual.make K (level n) ls.reverse hn hr ps) ls =
    footprint ps.length n ls := by
  rw [readerCost,labels,Dual.make_size,
    tuple_perm ((ordered K _ _ hn hr ps).trans (reverse_moves _ _ _))]
  rfl

theorem reader_capacity [Fact (μ^2 ≤ n)] (K : Type) [Lean.Grind.CommRing K]
    (hn : 513 ≤ n) (hs : 0 < s) (group : bands ∈ mesh n)
    (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3)
    (ps : List (Shape n)) (len : ps.length = s) :
    let b := piece n bands before.length
    let l := Dual.make K (level n) b.reverse (by omega : 2 ≤ n)
        (Population.mesh_size (by omega)).2.1 ps
    2^(22*scale s n) * readerCost l b ≤ dots n s before i := by
  dsimp only
  erw [reader_cost,len]
  exact (block hn hs group align cut i).2.2.2

end
end ThinMatmul.LiveCap
