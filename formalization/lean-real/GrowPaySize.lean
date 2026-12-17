import GrowPaySizeLoss

/-! Split off the full power-of-two multiplicity before paying for the
next interpolation root. The retained integer is chosen once, independently
of the number of groups actually used. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {δ c x K : ℝ} {t n q j I ℓ : ℕ} {a : Tail.Jobs}
variable {R y : ℝ} {J : ℕ}


theorem split_pool (hx : 128≤x) (hy : (n:ℝ)/2 + ell x + 2 ≤ y-n)
    (hj : pow y ≤ J) :
    ∃ I:ℕ, 2^n*I ≤ J ∧ pow ((n:ℝ)/2) ≤ I ∧
      (1-1/x)*(J:ℝ) ≤ (I:ℝ)*2^n ∧ pow (y-n-1) ≤ I := by
  let w := (J:ℝ)/2^n
  let I := ⌊w⌋₊
  have eq : w*2^n = J := div_mul_cancel₀ _ (by positivity)
  have low : pow (y-n) ≤ w := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^n)
    rw [eq,←npow,←prod,sub_add_cancel]
    exact hj
  have use : x ≤ w := (scale_bound hx).trans ((mono
    (show (ell x:ℝ)≤y-n by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).trans low)
  have pw : 0≤w := by linarith
  have upper : (I:ℝ)*2^n ≤ J :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le pw) (by positivity)).trans_eq eq
  have fresh : w < I+1 := Nat.lt_floor_add_one w
  have keep : pow (y-n-1) ≤ I := by
    have e : 2*pow (y-n-1)=pow (y-n) := by rw [←pone,←prod,add_sub_cancel]
    linarith
  have ratio : 1 ≤ (1/x)*w := by
    rw [one_div,inv_mul_eq_div,one_le_div (by linarith : 0<x)]
    exact use
  have floor : (1-1/x)*w ≤ I := by linarith only [fresh,ratio]
  refine ⟨I,?_,?_,?_,keep⟩
  · rw [Nat.mul_comm]
    exact_mod_cast upper
  · exact (mono (by linarith [(Nat.cast_nonneg (α:=ℝ) (ell x))])).trans keep
  have paid := mul_le_mul_of_nonneg_right floor (by positivity : (0:ℝ)≤2^n)
  rwa [mul_assoc,eq] at paid

theorem pay_size (hr : 1≤R) (hl : 16 ≤ ell x) (hx : 128 ≤ x)
    (hn : R*(ell x:ℝ)^3≤n) (nx : (n:ℝ)≤x)
    (hy : (n:ℝ)/2 + ell x + 2 ≤ y-n) (hj : pow y ≤ J) :
    ∃ I:ℕ, 2^n*I ≤ J ∧ pow ((n:ℝ)/2) ≤ I ∧
      ∀ t:ℕ, (t:ℝ) ≤ R*ell x →
        (1-2*(1/x))*(J:ℝ) ≤ (I:ℝ)*2^n*((1-Grid.loss (grid (ell x)))^11)^t ∧
        (t:ℝ)*leak (ell x) ≤ 1/x ∧
        ∀ h:ℝ, pow (-(150*R*(ell x:ℝ)^2)) ≤ h →
          pow (y-n-151*R*(ell x:ℝ)^2) ≤ (I:ℝ)*h := by
  obtain ⟨I,top,room,ratio,rest⟩ := split_pool hx hy hj
  refine ⟨I,top,room,?_⟩
  intro t ht
  obtain ⟨safe,risk⟩ := root_cost hl hx (time_bound hr hl hn nx ht)
  have fee : 0 ≤ 1-1/x := sub_nonneg.mpr ((div_le_one (by linarith : 0<x)).mpr (by linarith))
  refine ⟨?_,risk,?_⟩
  · refine le_trans ?_ (mul_le_mul ratio safe fee (by positivity))
    have m : 1-2*(1/x) ≤ (1-1/x)*(1-1/x) := by linarith [sq_nonneg (1/x)]
    linarith only [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) J)]
  intro h hh
  refine le_trans ?_ (mul_le_mul rest hh (pos _).le (Nat.cast_nonneg _))
  rw [← prod]
  apply mono
  have a := mul_le_mul hr (one_le_pow₀ (show (1:ℝ)≤ell x by linarith [big hl]) (n:=2))
    zero_le_one (by linarith : 0≤R)
  linarith only [a]

end
end ThinMatmul.Border.Grow
