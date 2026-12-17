import TiltFillBase

/-! The biased denominator for the two outer residual sides.
The floor costs at most two units in the coefficient of q. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open ShortListScale Real
noncomputable section

variable {n q L : ℕ} {A D R x y G : ℝ}

theorem floor_bounds (hn : 513 ≤ n) (base : (n:ℝ) ≤ G)
    (cap : G ≤ 5*(n:ℝ)/4) (hx : 3*(n:ℝ)*Φ n ≤ x)
    (q : ℕ) (e : q = ⌊x/G⌋₊) :
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
    (q:ℝ)*G ≤ x ∧ x ≤ (q:ℝ)*G + 2*q := by
  have mass : (n:ℝ) ≤ Φ n := by
    have h := (BlockVariance.parameters hn).1
    exact_mod_cast Nat.le_mul_of_pos_right n (by omega : 0 < BlockVariance.sigma n)
  have big : (513:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have gp : 0 < G := np.trans_le base
  have xp : 0 ≤ x := le_trans (by positivity) hx
  have first : (q:ℝ)*G ≤ x := by
    rw [e]; exact (le_div_iff₀ gp).mp (Nat.floor_le (by positivity))
  have last : x < ((q:ℝ)+1)*G := by
    rw [e]; exact (div_lt_iff₀ gp).mp (Nat.lt_floor_add_one _)
  have room : x/(2*n) ≤ q := by
    rw [div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    have a := mul_le_mul_of_nonneg_left (big.trans mass) np.le
    have b := last.trans_le (mul_le_mul_of_nonneg_left cap (by positivity))
    linarith only [hx,a,b,np]
  have enough : (Φ n:ℝ) ≤ q := by
    refine le_trans ?_ room
    rw [le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))]
    linarith only [hx,show 0 ≤ (n:ℝ)*Φ n by positivity]
  refine ⟨by exact_mod_cast enough,room,(le_div_iff₀ np).mpr ?_,first,?_⟩
  · exact (mul_le_mul_of_nonneg_left base (by positivity)).trans first
  · linarith only [last,cap,mass,enough,np]

theorem dimensions_bounds (ha : 1 ≤ A) (hl : 2 ≤ (L:ℝ)) (s : A ≤ scale n)
    (allow : L+A ≤ D)
    (first : (q:ℝ)*((n:ℝ)+L*scale n+(R+A)) ≤ x)
    (last : x ≤ (q:ℝ)*((n:ℝ)+L*scale n+(R+A)) + 2*q)
    (copies : |2*y - 2*L*q*scale n| ≤ A*q) :
    (q:ℝ)*scale n ≤ y ∧ y ≤ D*q*scale n ∧
    R*q ≤ x-y-(n:ℝ)*q ∧ x-y-(n:ℝ)*q ≤ (R+2*A+2)*q := by
  have ap : 0 ≤ A := by linarith
  have sp : 0 ≤ scale n := by linarith
  have qp : (0:ℝ) ≤ q := by positivity
  have aq : 0 ≤ A*q := by positivity
  have bound := mul_le_mul_of_nonneg_right s qp
  have l := mul_le_mul_of_nonneg_right hl (show 0 ≤ (q:ℝ)*scale n by positivity)
  have h := mul_le_mul_of_nonneg_right allow (show 0 ≤ (q:ℝ)*scale n by positivity)
  have m := le_mul_of_one_le_right aq (ha.trans s)
  obtain ⟨lo,hi⟩ := abs_le.mp copies
  exact ⟨by linarith only [bound,l,lo,aq],by linarith only [h,m,aq,hi],
    by linarith only [first,hi,aq],by linarith only [last,lo,aq]⟩

end
end ThinMatmul.Cascade
