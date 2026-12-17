import LiveRing

/-! Finite arithmetic over the localized Fourier ring. The integer
widths and the exponent widths contribute to the expression size. -/
set_option autoImplicit false
namespace ThinMatmul.IntegralAlgebra.Modular

inductive Expr (M : ℕ) where
  | int (a : ℤ)
  | rootPower (p : Part M) (e : ℕ)
  | inv
  | add (a b : Expr M)
  | neg (a : Expr M)
  | mul (a b : Expr M)

namespace Expr
variable {M : ℕ}

def size : Expr M → ℕ
  | .int a => 1 + a.natAbs.log2
  | .rootPower _ e => 1 + e.log2
  | .inv => 1
  | .add a b | .mul a b => 1 + a.size + b.size
  | .neg a => 1 + a.size

attribute [local instance high] wired

def eval (hm : 0 < M) : Expr M → K hm
  | .int a => (extension hm).h.map ((tower M).D.embed a)
  | .rootPower p e => (extension hm).h.map (root p ^ e)
  | .inv => (extension hm).c
  | .add a b => a.eval hm + b.eval hm
  | .neg a => -a.eval hm
  | .mul a b => a.eval hm * b.eval hm

end Expr
end ThinMatmul.IntegralAlgebra.Modular
