import GrowForestScale
import GrowTopDef

/-! Start on the rounded panel and accumulate the error of all roots. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Fine (left right size pow)
variable {δ R A Z D x y ρ : ℝ} {d J : ℕ} {V : Box}

theorem starting (cfg : Config δ R A Z D x ρ d)
    (hy : 1024 ≤ y) (le : y ≤ x) (sm : 16*(d:ℝ) ≤ y)
    (len : (plan d 0 ⌊2*y-2*d⌋₊).length ≤ 10*ell x)
    (init : Fine.Seed V ρ (d:ℝ) (2*d) (Flex.c δ))
    (row : V 1 = size (left ρ d)) (col : V 2 = size (right ρ d))
    (enough : pow (2*y-2*d) ≤ (J:ℝ)) :
    Line δ R A Z x ρ y d 0 ⌊2*y-2*d⌋₊ 0 J V 0 := by
  obtain ⟨good,up⟩ := Flex.initial cfg.sc cfg.lo cfg.hi cfg.big (Fine.big cfg.hl) sm
    init row col
  have rem : d ≤ ⌊2*y-2*d⌋₊ := Nat.le_floor (by linarith only [sm,hy])
  refine ⟨good,init.pos,by simpa using up,by simpa using len, by omega, by simp,?_,le,by linarith⟩
  simp only [credit,Nat.cast_zero,zero_mul,sub_zero]
  exact (Fine.mono (Nat.floor_le (by linarith only [sm,hy]))).trans enough

theorem initial_volume (row : V 1 = size (left ρ d)) (col : V 2 = size (right ρ d)) :
    pow (2*(d:ℝ)) ≤ (V 1:ℝ)*V 2 := by
  rw [row,col,show 2*(d:ℝ)=left ρ d + right ρ d by unfold left right;ring,Fine.prod]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Fine.pos _).le (Nat.cast_nonneg _)

end ThinMatmul.Border.Grow
end
