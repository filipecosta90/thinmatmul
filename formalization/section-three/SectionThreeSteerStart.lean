import GrowInduct

/-! The first root consumes half the remaining bit budget. Its length
pays for all group shifts and leaves a half-sized adaptive suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Filter
open Rate (ell)
open Fine (pow)
variable {δ R A Z D x ρ : ℝ} {d n w : ℕ}

structure Start (R x : ℝ) (d w n : ℕ) : Prop where
  dn : d ≤ n
  spent : 2*(n:ℝ) ≤ 2*x-2*d
  bound : (n:ℝ) ≤ x
  scale : R*(ell x:ℝ)^4 ≤ n
  length : ((n::plan d n (w-n)).length:ℝ) ≤ 10*ell x
  total : ((n::plan d n (w-n)).sum:ℝ) ≤ 2*x
  large : x/16 ≤ (n:ℝ)

theorem start (cfg : Config δ R A Z D x ρ d)
    (budget : (12*R+1)*(ell x:ℝ)^3/√x ≤ 1/6)
    (eq : w = ⌊2*x-2*d⌋₊) (half : n = w/2) : Start R x d w n := by
  have hx := cfg.xp
  have hd := cfg.small
  have hr := cfg.rp
  have xp : 0 < x := by linarith
  have lv : 1 ≤ (ell x:ℝ) := by linarith [Fine.big cfg.hl]
  have upper : (w:ℝ) ≤ 2*x-2*d := by rw [eq];exact Nat.floor_le (by linarith)
  have lower : 2*x-2*d < (w:ℝ)+1 := by rw [eq];exact Nat.lt_floor_add_one _
  have low : (w:ℝ) ≤ 2*n+1 := by exact_mod_cast (show w ≤ 2*n+1 by omega)
  have high : 2*(n:ℝ) ≤ w := by exact_mod_cast (show 2*n ≤ w by omega)
  have dn : d ≤ n := by exact_mod_cast (show (d:ℝ) ≤ n by linarith)
  have large : x/2 ≤ (n:ℝ) := by linarith
  have pay : ((12*R+1)*(ell x:ℝ)^3)^2 ≤ (n:ℝ) := by
    have p := (div_le_iff₀ (sqrt_pos_of_pos xp)).mp budget
    have t := pow_le_pow_left₀ (show 0 ≤ (12*R+1)*(ell x:ℝ)^3 by positivity) p 2
    rw [mul_pow (1/6:ℝ),sq_sqrt xp.le] at t
    linarith only [t,large,hx]
  have len : (n::plan d n (w-n)).length ≤ 10*ell x := by
    have cnt := (capacity d n (w-n) cfg.dp).1
    have a := ell_bound xp.le (n:=d+n+(w-n)) (by
      rw [show d+n+(w-n) = d+w by omega]
      push_cast
      linarith only [upper,Nat.cast_nonneg (α:=ℝ) d])
    have b := ell_bound xp.le (n:=w-n-1) ((Nat.cast_le.mpr (show w-n-1≤w by omega)).trans
      (by linarith only [upper,Nat.cast_nonneg (α:=ℝ) d]))
    have := cfg.hl
    rw [List.length_cons]
    omega
  refine ⟨dn,high.trans upper,by linarith [Nat.cast_nonneg (α:=ℝ) d],?_,
    by exact_mod_cast len,?_,by linarith⟩
  · have s : R*(ell x:ℝ)^2 ≤ (12*R+1)*(ell x:ℝ)^3 :=
      mul_le_mul (by linarith) (pow_le_pow_right₀ lv (by decide)) (sq_nonneg _)
        (by linarith)
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) s 2).trans pay)
    rw [mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide)) (by positivity)
  · have h := (capacity d n (w-n) cfg.dp).2.1
    rw [List.sum_cons]
    exact (Nat.cast_le.mpr (show n+(plan d n (w-n)).sum ≤ w by omega)).trans
      (by linarith only [upper,Nat.cast_nonneg (α:=ℝ) d])

end ThinMatmul.Border.Grow.Half
end
