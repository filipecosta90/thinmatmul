import GrowSharpDef
import OcMulti
import TossRefresh

/-! The same schedule can be priced at any continuation threshold B.
Here y is the size in bits and x controls the precision of each step. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Fine (left right size pow goal)
open Tail.Toss (κ)
universe u
variable {δ H x y ρ U B b q : ℝ} {K : Type u} [Field K]

def Bound (K : Type u) [Field K] (ρ y U c : ℝ) : Prop :=
  ∃ r : ℕ, Ranked r (multiplication K (size (left ρ y)) (size (right ρ y))
    (size (goal ρ y + U))) ∧ (r:ℝ) ≤ c*pow (2*y)

def Window (δ H x y : ℝ) : Prop :=
  ∃ ns : List ℕ, (ns.length:ℝ) ≤ 10*ell x ∧ (ns.sum:ℝ) ≤ 2*y ∧
    (∃ n ∈ ns, y/16 ≤ (n:ℝ)) ∧
    ∀ {B U q b : ℝ}, 1≤q → q≤2 → 1/x≤b → b≤1/6 →
      1/q-b ≤ Occupancy.multi ns
        (fun t => if (ns.sum:ℝ)/2+B ≤ t then 1 else 0) - 42*(ell x:ℝ)/x →
      ∀ ρ : ℝ, 2*δ ≤ ρ → ρ ≤ 1-2*δ → H*(ell x:ℝ)^3 + U ≤ κ ρ*B →
        ∀ (K : Type u) [Field K], Bound K ρ y U (q+64*b)

def Supply (δ : ℝ) : Prop :=
  ∃ H : ℝ, 1≤H ∧ ∀ᶠ x:ℝ in atTop, ∀ y:ℝ, 1024≤y → y≤x →
    logb 2 x ≤ δ*y → H*(ell x:ℝ)^3 ≤ y → Window.{u} δ H x y

end ThinMatmul.Border.Grow
end
