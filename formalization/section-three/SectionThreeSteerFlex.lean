import SectionThreeSteerFlexControl

/-! A half-size step contracts the normalized steering error. The slack
covers both the random fluctuation and the residual logarithmic grid error. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
noncomputable section
namespace ThinMatmul.Border.Flex
open Real
open Fine (lg)
open Tail.Toss (κ)
variable {δ ρ Δ Δ' y L A B M C K T : ℝ} {d s w : ℕ} {V W : Box}

private theorem remaining_ratio {P R : ℝ} (lp : 0 < L) (wp : 0 < P)
    (rp : 0 ≤ R) (ratio : 16*R ≤ 9*P) :
    R/P * √(L*P) ≤ (3/4)*√(L*R) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ wp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ratio (show 0 ≤ R*L*P by positivity)]

theorem steer_balance {f : ℝ}
    (h : |deficit y ρ Δ w V| ≤ A*√(L*w))
    (sc : Scale δ C K A B M) (lo : 2*δ ≤ ρ) (hi : ρ ≤ 1-2*δ)
    (big : M*L^3 ≤ (d:ℝ)) (wl : d ≤ w) (l : 1 ≤ L) (half : n d s w = w/2)
    (near : |f-choose δ y ρ Δ w V*n d s w| ≤ C*√(n d s w*L))
    (drift : |lg (W 2)-lg (V 2)-f-(Δ'-Δ)| ≤ 1/2) :
    |deficit y ρ Δ' (w-n d s w) W| ≤ A*√(L*(↑(w-n d s w):ℝ)) := by
  let R := ((w-n d s w:ℕ):ℝ)
  let N := (n d s w:ℝ)
  have large : 9 ≤ (d:ℝ) := le_trans sc.mp
    ((le_mul_of_one_le_right (by linarith only [sc.mp] : 0 ≤ M) (one_le_pow₀ l)).trans big)
  have d9 : 9 ≤ d := by exact_mod_cast large
  have wn : n d s w ≤ w := by omega
  have wp : 0 < (w:ℝ) := Nat.cast_pos.mpr (by omega)
  have lp := zero_lt_one.trans_le l
  have rp : 0 ≤ R := Nat.cast_nonneg _
  have res : R=(w:ℝ)-N := Nat.cast_sub wn
  have ratio : 16*R ≤ 9*(w:ℝ) := by
    unfold R
    exact_mod_cast (show 16*(w-n d s w) ≤ 9*w by omega)
  have attenuation := remaining_ratio lp wp rp ratio
  have eq : deficit y ρ Δ w V + (choose δ y ρ Δ w V - ρ)*N =
      (R/w)*deficit y ρ Δ w V := by
    rw [(steer_control h sc lo hi big wl l half).1,res]
    unfold deficit
    field_simp
    ring
  have before : |deficit y ρ Δ w V + (choose δ y ρ Δ w V - ρ)*N|
      ≤ (3/4)*A*√(L*R) := by
    rw [eq,abs_mul,abs_of_nonneg (div_nonneg rp wp.le)]
    refine (mul_le_mul_of_nonneg_left h (div_nonneg rp wp.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left attenuation (zero_le_one.trans sc.ap)]
  have nv : √(N*L) ≤ √(L*R) := sqrt_le_sqrt (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show n d s w ≤ w-n d s w by omega)) lp.le)
  have nh : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ n d s w by omega)
  have x1 : 1 ≤ √(N*L) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le nh l)
  have st := mul_le_mul_of_nonneg_right sc.steer (sqrt_nonneg (L*R))
  have mv := mul_le_mul_of_nonneg_left nv (zero_le_one.trans sc.cp)
  have accounting : deficit y ρ Δ' (w-n d s w) W =
      (deficit y ρ Δ w V+(choose δ y ρ Δ w V-ρ)*N) +
      (f-choose δ y ρ Δ w V*N) + (lg (W 2)-lg (V 2)-f-(Δ'-Δ)) := by
    unfold deficit N
    rw [Nat.cast_sub wn]
    ring
  rw [accounting,abs_le]
  constructor <;> linarith only [st,mv,nv,x1,(abs_le.mp before).1,(abs_le.mp before).2,
    (abs_le.mp near).1,(abs_le.mp near).2,(abs_le.mp drift).1,(abs_le.mp drift).2]

end ThinMatmul.Border.Flex
end
