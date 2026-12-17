import CurvePrefix

/-! Perturb the three held-axis weights by adding one to each
integer part and normalizing. The gain floor survives even at equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ThinMatmul.Aspect.Splits.Mesh
open Real

theorem perturb {n : ℕ} {x y X Y D : ℝ}
    (hx : 0≤x) (hy : 0≤y) (sum : x+y≤1) (hn : 513≤n)
    (lx : n*x+1≤X) (ux : X≤n*x+2) (ly : n*y+1≤Y) (uy : Y≤n*y+2)
    (ld : n≤D) (ud : D≤n+6) (lower : 1/(18*√(n:ℝ)) ≤ 4*x*y) :
    1/(18*√(n:ℝ)) ≤ 4*(X/D)*(Y/D) ∧ |4*(X/D)*(Y/D) - 4*x*y| ≤ 128/n := by
  have hn' : (513:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have dp : 0<D := np.trans_le ld
  have yp : 0≤Y := by linarith only [ly,mul_nonneg np.le hy]
  have xp : 0≤X := by linarith only [lx,mul_nonneg np.le hx]
  have lo := mul_le_mul lx ly (by positivity) xp
  have hi := mul_le_mul ux uy yp (by positivity)
  have dl : (n:ℝ)^2 ≤ D^2 := by gcongr
  have du : D^2 ≤ ((n:ℝ)+6)^2 := by gcongr
  have dp' : 0<D^2 := sq_pos_of_pos dp
  have eq : 4*(X/D)*(Y/D) = 4*X*Y/D^2 := by ring
  rw [eq]
  constructor
  · let g := (1/(18*√(n:ℝ)))/4
    have gg : 0 ≤ g := by unfold g;positivity
    have gl : g ≤ x*y := by unfold g;linarith only [lower]
    have gu : g ≤ 1/100 := by
      have ge : 2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      unfold g
      rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
      linarith only [ge]
    have am : 20*g ≤ x+y := by
      nlinarith only [mul_le_mul_of_nonneg_left gu gg,gl,sq_nonneg (x-y),hx,hy,gg]
    have earn : g * D^2 ≤ X*Y :=
      calc
        _ ≤ g*((n:ℝ)+6)^2 := mul_le_mul_of_nonneg_left du gg
        _ ≤ (n*x+1)*(n*y+1) := by
          linarith only [mul_le_mul_of_nonneg_left gl (sq_nonneg (n:ℝ)),
            mul_le_mul_of_nonneg_left am np.le, mul_le_mul_of_nonneg_right
              (show (36:ℝ) ≤ 8*n by linarith) gg]
        _ ≤ _ := lo
    rw [le_div_iff₀ dp']
    unfold g at earn
    linarith only [earn]
  · have xy : x*y≤1 := by nlinarith [sq_nonneg (x-y)]
    have allowance : (128:ℝ)*n ≤ 128/n*D^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ np]
      linarith only [dl]
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ dp',div_le_iff₀ dp']
    constructor
    · linarith only [allowance,lo,mul_le_mul_of_nonneg_left du (mul_nonneg hx hy),
        mul_le_mul_of_nonneg_left xy (by positivity : 0≤12*(n:ℝ)+36),
        mul_nonneg np.le hx, mul_nonneg np.le hy, hn']
    · linarith only [allowance,hi,mul_le_mul_of_nonneg_left dl (mul_nonneg hx hy),
        mul_le_mul_of_nonneg_left sum np.le,hn']

end ThinMatmul.Aspect.Splits.Mesh
