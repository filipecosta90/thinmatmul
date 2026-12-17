import CurvePrefix

/-! Seven integer fields for each step of the shape compiler. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Mesh

structure Token where
  tag : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq

def Token.Small (u : Token) (M : ℕ) :=
  u.tag ≤ M ∧ u.a ≤ M ∧ u.b ≤ M ∧ u.c ≤ M ∧ u.i ≤ M ∧ u.j ≤ M ∧ u.k ≤ M

end ThinMatmul.Aspect.Mesh
