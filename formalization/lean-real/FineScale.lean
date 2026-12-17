import FineSeed
import RateData

/-! The common rounding grid and the per-group budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Fine
open Real
variable {ℓ j : ℕ}

def grid (ℓ : ℕ) := 2^(10*ℓ)
def height (ℓ j : ℕ) := 2^(500*j*ℓ)
def bound (ℓ : ℕ) := 2^(4*ℓ)
def cutoff (ℓ : ℕ) := pow (-(100*ℓ))
def leak (ℓ : ℕ) := pow (-(3*ℓ))
def coarse (q ℓ : ℕ) := 150*(q:ℝ)*ℓ
def band (n : ℕ) := 2*2^((n-1).log2+1)

theorem ppower (x : ℝ) (n : ℕ) : (pow x)^n = pow (x*n) := by
  unfold pow; rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
theorem pzero : pow 0 = 1 := rpow_zero _
theorem pone : pow 1 = 2 := rpow_one _
theorem pnat (n : ℕ) : ((2^n : ℕ):ℝ) = pow n := by rw [npow];push_cast;rfl
theorem grid_eq : (grid ℓ:ℝ) = pow (10*ℓ) := by rw [grid,pnat];push_cast;rfl
theorem height_eq : (height ℓ j:ℝ) = pow (500*j*ℓ) := by rw [height,pnat];push_cast;rfl
theorem bound_eq : (bound ℓ:ℝ) = pow (4*ℓ) := by rw [bound,pnat];push_cast;rfl
theorem grid_log : lg (grid ℓ) = 10*ℓ := by unfold lg; rw [grid_eq,logs]
theorem height_log : lg (height ℓ j) = 500*j*ℓ := by unfold lg; rw [height_eq,logs]
theorem grid_fine (hl : 16 ≤ ℓ) : 4 ≤ grid ℓ :=
  Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ 10*ℓ)
theorem big (hl : 16 ≤ ℓ) : (16:ℝ) ≤ ℓ := by exact_mod_cast hl
theorem five (hl : 16 ≤ ℓ) : 65536 ≤ pow (ℓ:ℝ) := by
  rw [←pnat]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hl)

end ThinMatmul.Border.Fine
