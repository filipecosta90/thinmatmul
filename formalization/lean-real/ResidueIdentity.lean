import ResidueSyntax
import WindowResidue

/-! The inverse of M can be replaced by -B modulo M*B+1.
This identity is applied before any divisions take place. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr
open Residue
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M : ℕ}

/-- An unreduced value used only to specify the modular evaluator. -/
def replaceInv (B : ℕ) : Expr M → E M
  | .int a => (tower M).D.embed a
  | .rootPower p e => root p ^ e
  | .inv => (tower M).D.embed (-(B:ℤ))
  | .add a b => a.replaceInv B + b.replaceInv B
  | .neg a => -a.replaceInv B
  | .mul a b => a.replaceInv B * b.replaceInv B

theorem substitute (hm : 0 < M) (B : ℕ) (x : Expr M) :
    Cong B (x.eval hm) ((extension hm).h.map (x.replaceInv B)) := by
  induction x with
  | int a => exact Cong.refl _ _
  | rootPower p e => exact Cong.refl _ _
  | inv =>
    rw [replaceInv, map_neg_nat]
    exact inverse hm B
  | add x y hx hy =>
    rw [replaceInv,(extension hm).h.add]
    exact hx.add hy
  | neg x hx =>
    rw [replaceInv, map_neg]
    exact hx.neg
  | mul x y hx hy =>
    rw [replaceInv,(extension hm).h.mul]
    exact hx.mul hy

end ThinMatmul.IntegralAlgebra.Modular.Expr
