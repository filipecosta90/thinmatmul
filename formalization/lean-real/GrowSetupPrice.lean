import GrowSetupRoom
/-! A reserve of half the root exponent pays for the state grid and the
maximum bundle even after all preceding groups. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {δ c x K : ℝ} {t n q j I ℓ : ℕ} {a : Tail.Jobs}

namespace Partition

theorem reserve (h : Partition x c n q j) :
    4000*((q:ℝ)+j)*ell x ≤ n :=
  h.room.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h.rate)

theorem stored (h : Partition x c n q j) (hI : pow ((n:ℝ)/2) ≤ I) :
    (grid (ell x):ℝ)*Grid.capacity (grid (ell x)) (height (ell x) j) ≤
      (I:ℝ)*survival (grid (ell x)) (Fine.cutoff (ell x))^q := by
  have val : pow (2*((n:ℝ)/4)) ≤ I := by rw [show 2*((n:ℝ)/4)=(n:ℝ)/2 by ring]; exact hI
  refine le_trans ?_ (cushion h.hi val le_rfl)
  have fg := grid_fine h.hi
  have cap : (Grid.capacity (grid (ell x)) (height (ell x) j):ℝ) ≤
      (2*(grid (ell x):ℝ)*height (ell x) j)^3 := by
    exact_mod_cast Global.raw_capacity (show 0 < grid (ell x) by omega) (height (ell x) j)
  refine (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans ?_
  rw [grid_eq,height_eq,←pone,←prod,←prod,ppower,←prod]
  apply mono
  have u := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) h.qp
  have v : 0 ≤ (j:ℝ)*ell x := by positivity
  unfold coarse
  push_cast
  linarith only [h.reserve,u,v,big h.hi]

theorem losses (h : Partition x c n q j) (ht : t ≤ q) :
    (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2 := by
  have g := grid_fine h.hi
  rw [Grid.loss,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have z : pow (1+4*ell x) ≤ pow (10*ell x) := mono (by linarith [big h.hi])
  rw [prod,pone,←bound_eq,←grid_eq] at z
  linarith only [z,h.headroom,(Nat.cast_le.mpr ht).trans h.count,h.size,h.base]

theorem retain (hl : 16 ≤ ℓ) (hq : (q:ℝ) ≤ K*ℓ) (ht : t≤q) :
    pow (-(150*K*(ℓ:ℝ)^2)) ≤ survival (grid ℓ) (Fine.cutoff ℓ)^t := by
  refine le_trans ?_ (pow_le_pow_left₀ (pos _).le (safe hl) t)
  rw [ppower]
  apply mono
  linarith only [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ht).trans hq)
    (Nat.cast_nonneg (α:=ℝ) ℓ)]

end Partition

end
end ThinMatmul.Border.Grow
