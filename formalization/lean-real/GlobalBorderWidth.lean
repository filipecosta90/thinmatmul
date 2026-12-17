import GlobalBorderAccount
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {c x y s n k ℓ d j t : ℕ} {C : ℝ} {z : Fin 3 → ℝ}
    {l : List ℕ}


theorem log_radix (ℓ : ℕ) : logb 2 (2*(radix ℓ:ℝ)) = 1+100*ℓ := by
  rw [radix,Nat.cast_pow,Nat.cast_ofNat,Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

namespace Account
variable (h : Account z C c ℓ s n d l)
include h

theorem width (i : Fin 3) (j : ℕ) : 2*radix ℓ ≤ packet c ℓ z j i := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (low_side _)
  have e := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
    (show 0 < 2*(radix ℓ:ℝ) by have := radix_ge h.bits; positivity)
  rw [←e,log_radix]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hp : (1024:ℝ) ≤ speed c := by exact_mod_cast (rates (cpos h.rate h.cover)).1
  have hl : 1 ≤ (ℓ:ℝ) := by exact_mod_cast (show 1≤ℓ by have := h.bits;omega)
  have he : 1 ≤ gain z i*j+(ℓ:ℝ) := hl.trans (le_add_of_nonneg_left (mul_nonneg (gain_range h.valid i).1 (by positivity)))
  unfold ask
  have lower := le_mul_of_one_le_right (show 0 ≤ (speed c:ℝ)*ℓ by positivity) he
  linarith only [lower,hl,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) ℓ)]

theorem size (j : ℕ) (hj : j∈l) (i : Fin 3) :
    32*(((j*radix ℓ:ℕ):ℝ)+1)*2^((1+logb 2 (2*(radix ℓ:ℝ)))*Dyad.quota z C ℓ j i)
      ≤ packet c ℓ z j i := by
  have hl : 1 ≤ (ℓ:ℝ) := by exact_mod_cast (show 1≤ℓ by have := h.bits;omega)
  have jr : j ≤ 2^ℓ := (h.lengths.le hj).trans ((Nat.le_add_left ..).trans h.time)
  have raw : 32*(j*radix ℓ+1) ≤ 2^(108*ℓ) := by
    have hr := Nat.mul_le_mul_right (radix ℓ) jr
    unfold radix at hr ⊢
    rw [←pow_add] at hr
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show 5+(ℓ+100*ℓ+1) ≤ 108*ℓ by
      have := h.bits; omega)
    refine le_trans ?_ v
    rw [pow_add 2 5,pow_succ]
    have p : 0 < 2^(ℓ+100*ℓ) := Nat.two_pow_pos _
    change 32*_ ≤ 32*_
    omega
  have pre : 32*(((j*radix ℓ:ℕ):ℝ)+1) ≤ (2:ℝ)^(108*(ℓ:ℝ)) := by
    rw [show 108*(ℓ:ℝ) = ((108*ℓ:ℕ):ℝ) by push_cast;rfl, Real.rpow_natCast]
    exact_mod_cast raw
  refine le_trans (mul_le_mul_of_nonneg_right pre (by positivity)) ?_
  apply le_trans _ (low_side _)
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),log_radix]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  let A := gain z i*j+ℓ
  have ha : 1 ≤ A := by
    unfold A
    exact hl.trans (le_add_of_nonneg_left (mul_nonneg (gain_range h.valid i).1 (by positivity)))
  have cp : 1 ≤ (c:ℝ) := h.rate.trans h.cover
  have dim : (2+100*ℓ)*C ≤ 102*(ℓ:ℝ)*c :=
    mul_le_mul (by linarith) h.cover (by linarith [h.rate]) (by positivity)
  have x := mul_le_mul_of_nonneg_right dim (show 0≤A by linarith)
  have guard := le_mul_of_one_le_right (show 0≤(ℓ:ℝ) by positivity)
    (one_le_mul_of_one_le_of_one_le cp ha)
  change 108*(ℓ:ℝ)+(1+(1+100*ℓ))*(C*A) ≤ (speed c:ℝ)*ℓ*A
  rw [speed,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [guard,x,hl]

end Account
end ThinMatmul.Border.Global
