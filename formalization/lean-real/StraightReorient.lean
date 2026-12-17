import StraightAdjoint
import StraightMatrix
import StraightRename

/-! Executable transposition before choosing the coefficient groups.
The new product calls use the old wire order exactly. -/
namespace ThinMatmul.Straight
open Transpose (basis)
open Rename (relabel eval_relabel)
open FiniteFormula (grid grid_nd)
variable {a b c : Nat}
namespace Bilinear
variable (P : MM a b c) [DecidableEq P.W]

def reorient : MM a c b where
  W := P.W
  wires := P.wires
  nd := P.nd
  x := Record.reverse P.wires (grid a c) P.nd grid_nd P.z
  y := relabel P.y Prod.swap id
  z := Record.reverse (grid a b) P.wires grid_nd P.nd P.x

theorem reorient_spec (ok : P.Correct) :
    P.reorient.Correct ∧ P.reorient.products = P.products ∧
      P.reorient.work ≤ a*c + 2*P.work := by
  let R := P.reorient
  let x := R.x
  let y := R.y
  let z := R.z
  have hx : x.gates.length = (grid a c).size + 2*P.z.gates.length :=
    (Record.reverse_spec P.wires (grid a c) P.nd grid_nd P.z).1
  have ex : x.eval = adjoint (grid a c).entries P.z.eval :=
    (Record.reverse_spec P.wires (grid a c) P.nd grid_nd P.z).2
  have hz : z.gates.length = P.products + 2*P.x.gates.length :=
    (Record.reverse_spec (grid a b) P.wires grid_nd P.nd P.x).1
  have ez : z.eval = adjoint P.wires.entries P.x.eval :=
    (Record.reverse_spec (grid a b) P.wires grid_nd P.nd P.x).2
  have ey : y.eval = (fun v : Input (Grid c b) => P.y.eval (fun i => v i.swap)) :=
    funext fun v => funext fun i => eval_relabel P.y Prod.swap id v i
  refine ⟨of_basis ?_,rfl,?_⟩
  · intro i j o
    have swap : (fun k : Grid b c => basis (K:=Int) j k.swap) = basis j.swap := by
      funext k
      simp only [basis,Transpose.put]
      split <;> split <;> grind
    have val : R.calcZ (basis i) (basis j) o = P.calcZ (basis o) (basis j.swap) i := by
      change z.eval (fun w => x.eval (basis i) w * y.eval (basis j) w) o = _
      simp only [ex,ey,ez,swap,calcZ]
      rw [P.z.matrix P.wires P.nd]
      apply Panel.total_congr
      intro w _
      simp only [adjoint_basis _ grid_nd]
      grind
    rw [val,ok]
    exact (prodAt_basis o j.swap i).trans (by simp only [Prod.fst_swap,Prod.snd_swap]; grind)
  · have size : (grid a c).size = a*c := by simp [grid]
    have hy : y.gates.length = P.y.gates.length := by simp [y,R,reorient,relabel]
    rw [size] at hx
    change x.gates.length + y.gates.length + P.products + z.gates.length ≤ _
    unfold work
    omega

end Bilinear
end ThinMatmul.Straight
