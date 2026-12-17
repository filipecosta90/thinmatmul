import BorderPairBudget
import BorderSync
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Paired
open Real
def pay (i : Fin 3) (x : Tail.Mark) (m : Tail.Move) (b : Bool) : ℝ :=
  let q := m.chance (1/2)
  if Dyad.mark (Global.aim x) (Global.aim m.aim) i then
    if m.aim = none then
      if b then 0 else logb 2 ((1+q)/(1-q))
    else -logb 2 (1-2*q)
  else 0
def bits (i : Fin 3) : Tail.Mark → List Tail.Move → List Bool → ℝ
  | x, m::l,b::w => pay i x m b + bits i (if b then m.aim else x) l w
  | _, _, _ => 0
end ThinMatmul.Border.Paired
