import FineScale
import Inventory
import LateSavings

/-! Lower bounds on surviving multiplicity at every group. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Fine
open Real
open Paired
variable {ℓ I t q : ℕ} {y : ℝ}

theorem fine_loss (hl : 16 ≤ ℓ) : 1/2 ≤ 1-Grid.loss (grid ℓ) := by
  have g : (4:ℝ) ≤ grid ℓ := by exact_mod_cast grid_fine hl
  have h : Grid.loss (grid ℓ) ≤ 1/2 := by
    unfold Grid.loss
    rw [div_le_iff₀ (by linarith : (0:ℝ)<grid ℓ)]
    linarith
  linarith

theorem safe (hl : 16 ≤ ℓ) :
    pow (-(150*ℓ)) ≤ survival (grid ℓ) (cutoff ℓ) := by
  have v : pow (-1) ≤ 1-Grid.loss (grid ℓ) := by
    rw [inverse,pone,←one_div];exact fine_loss hl
  rw [survival,le_div_iff₀ (by have := grid_fine hl; positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pos _).le v 7) (pos _).le)
  rw [grid_eq,ppower,ppower,cutoff,←prod,←prod]
  apply mono;push_cast;linarith [big hl]

theorem cushion (hl : 16 ≤ ℓ) (hI : pow (2*y) ≤ I) (ht : t ≤ q) :
    pow (2*y-coarse q ℓ) ≤ (I:ℝ)*survival (grid ℓ) (cutoff ℓ)^t := by
  have v := pow_le_pow_left₀ (pos _).le (safe hl) t
  refine le_trans ?_ (mul_le_mul hI v (by positivity) (by positivity))
  rw [ppower,←prod]
  apply mono
  unfold coarse
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr ht)
    (Nat.cast_nonneg (α:=ℝ) ℓ)]

end ThinMatmul.Border.Fine
