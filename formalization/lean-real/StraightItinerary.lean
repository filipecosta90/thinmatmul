import StraightOrders
import GroupSize
import StraightSteps

namespace ThinMatmul.Aspect.Scale
open MultiState (Leg)
open PackedBranch (Shapes Dots)
open Population (ell r)
open Shape (gain)
open Loan (trace roll)
noncomputable section

def seed (C n d : ℕ) := 2^(2*C*(r n*ell n)*ell n*d)
def capital (C d : ℕ) : Dots := fun _ => 2^(C*d)
def index : Leg → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

structure Itinerary (s : Size) (C A n d : ℕ) where
  ts : List Loan
  F : Shapes (2*d)
  G : Shapes (2*d)
  route : Route (2*d) n ts F G
  regular : GroupSize.Regular F
  cap : ∀ i, (F i).need ≤ 2^(n+1)
  live : PackedFourier.live G
  brief : Brief n (trace ts)
  admissible : ∀ l ∈ trace ts, SingleRun.admissible n l
  moves : SingleRun.moves (trace ts)*ell n ≤ 18*d
  integers : SingleRun.integers n (trace ts)*ell n ≤ 27*d
  groups : (trace ts).length ≤ 4*d
  jobs : ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l, j.p+1 ≤ 2*r n ∧ j.batch.s ≤ 2*d
  issued : (2:ℝ)^(outer C n d - (A:ℝ)*d) ≤ SingleRun.run n (seed C n d) (trace ts)
  low : ∀ i, (2:ℝ)^(2*n*d*gain s.a s.b s.c i-(A:ℝ)*d) ≤
    roll n (capital C d) ts (index i)
  high : ∀ i, (roll n (capital C d) ts (index i):ℝ) ≤
    2^(2*n*d*gain s.a s.b s.c i+(A:ℝ)*d)

end
end ThinMatmul.Aspect.Scale
