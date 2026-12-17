import TiltList
import TiltCascadeBase

/-! Geometry for filling a rectangle by a powered list. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real ShortListScale
noncomputable section

def side (p x : ℝ) := ⌈(2:ℝ)^(p*x)⌉₊
def κ (ρ : ℝ) := 2*ρ*(1-ρ)
def vol (x : ℝ) := (2:ℝ)^(2*x)

structure Fill (F : Formula) (n q M B : ℕ) (D ρ x y : ℝ) (u v : ℕ) : Prop where
  small : (q:ℝ)*scale n ≤ y
  big : y ≤ D*q*scale n
  size : vol y = (F.I:ℝ)
  rows : side (2*(1-ρ)) x ≤ side (2*(1-ρ)) y * F.x * u
  cols : side (2*ρ) x ≤ side (2*ρ) y * F.y * v
  arrays : 2^(B*q) ≤ min u v
  pad : (side (2*(1-ρ)) y:ℝ)*side (2*ρ) y * (F.x* (F.y:ℝ))*((u:ℝ)*v) ≤
    vol x*(1 + (2:ℝ)^(-(q:ℝ)))
  width : κ ρ * x - κ ρ * y + 2*κ ρ*M*q - D*q ≤ Real.logb 2 F.k

theorem side_pos (p x : ℝ) : 0 < side p x :=
  Nat.ceil_pos.mpr (by positivity)

theorem vol_le (ρ x : ℝ) :
    vol x ≤ (side (2*(1-ρ)) x:ℝ)*side (2*ρ) x := by
  rw [vol,show 2*x = 2*(1-ρ)*x + 2*ρ*x by ring,Real.rpow_add (by norm_num)]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)

end
end ThinMatmul.Cascade
