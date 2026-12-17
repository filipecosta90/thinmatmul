import Adaptive
import LivePathLoss
import LiveInput

/-! In every numbered root, a window removes exactly the length
difference dictated by its dyadic endpoints. -/
namespace ThinMatmul.LiveChart
namespace Ticket
open Cut
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open ReaderPolicy.DyadicBlock (itin_path)
noncomputable section
variable {m n d s k : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀}
    {es : List Stamp} {q : Plan s jobs F G}
variable {U : Dots} {rs ts : List Stamp} {jobs' : List Job} {F' : Shapes s}
    {x : Board s n k es V} {y : Board s n k ts U}
    {q' : Plan s jobs' F' G} {f : Flow (K hm) s W q V} {g : Flow (K hm) s W q' U}

theorem displacement (T : Ticket z p)
    (path : Path z x f (stamps n p.1) T.reader T.ranks y g) (i : Fin s) :
    (F i).x + 2^p.2.base = (F' i).x + 2^(p.2.base + p.1.length) := by
  have h := path.shrinkage i
  have legal : Legal (ReaderPolicy.choice 0 T.reader T.ranks i.val) (ticks p) :=
    (cfg n z).moves _ T.state T.ranks i
  rw [stamps,← ticks_eq p,shrink_amount _ legal] at h
  have shift := (itin_path (level n) p.2.base p.1.length).total_shift
  rw [List.map_reverse,List.sum_reverse] at shift
  rw [h,Nat.add_assoc]
  exact congrArg ((F' i).x + ·) shift

theorem exit_size (T : Ticket z p)
    (path : Path z x f (stamps n p.1) T.reader T.ranks y g)
    (size : ∀ i, (F i).x = 2^(p.2.base + p.1.length)) :
    ∀ i, (F' i).x = 2^p.2.base := by
  intro i
  have h := T.displacement path i
  rw [size] at h
  omega

theorem enter_size (T : Ticket z p)
    (path : Path z x f (stamps n p.1) T.reader T.ranks y g)
    (size : ∀ i, (F' i).x = 2^p.2.base) :
    ∀ i, (F i).x = 2^(p.2.base+p.1.length) := by
  intro i
  have h := T.displacement path i
  rw [size] at h
  omega

end
end Ticket
end ThinMatmul.LiveChart
