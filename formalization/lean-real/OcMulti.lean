import OcMultiBounds

/-! A uniform half-probability estimate for a sum of restarted
occupations. Conditional on the cuts, account for the actual initial
delay directly in the interval length before taking expectations. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Real
variable {n S : ℕ} {ns : List ℕ} {x D : ℝ}

private theorem conditional (hn : 64 ≤ n) (hd : 0 ≤ D)
    (z : ℝ × List ℝ) (hz : 0 ≤ z.1) (sz : z.1+z.2.sum=(S:ℝ)) :
    1/2 ≤ fair z.2 (fun u => if (S:ℝ)/2+D ≤ u then 1 else 0) +
      (4/√(↑(n/32:ℕ):ℝ))*((1+D)+(1/2)*z.1) +
      (1024/(n:ℝ)^2)*loss (center n-heavy z.2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  by_cases enough : n/32 ≤ heavy z.2
  · have lo := half z.2 (show 0<n/32 by omega) enough (show 0 ≤ D+z.1/2 by positivity)
    rw [show z.2.sum/2+(D+z.1/2)=(S:ℝ)/2+D by linarith] at lo
    rw [div_mul_eq_mul_div,show (1+D)+(1/2)*z.1 = 1+(D+z.1/2) by ring]
    have p : 0 ≤ (1024/(n:ℝ)^2)*loss (center n-heavy z.2) :=
      mul_nonneg (by positivity) (loss_nonneg _)
    linarith only [lo,p]
  · have small : (n:ℝ) + 32*heavy z.2 ≤ 8*(↑(n/2:ℕ):ℝ) := by
      exact_mod_cast (show n + 32*heavy z.2 ≤ 8*(n/2) by omega)
    have cmp : (n:ℝ)/32 ≤ center n - heavy z.2 := by unfold center;linarith
    have large : 1 ≤ (1024/(n:ℝ)^2)*loss (center n-heavy z.2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have ss := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/32)
        (cmp.trans (le_max_left _ 0)) 2
      unfold loss
      linarith
    have pos : 0 ≤ fair z.2 (fun u => if (S:ℝ)/2+D ≤ u then 1 else 0) := by
      refine (fair_const z.2 0).ge.trans (fair_mono _ ?_)
      intro x;split <;> norm_num
    exact le_trans (show 1/2 ≤ (1024/(n:ℝ)^2)*loss (center n-heavy z.2) by linarith)
      (le_add_of_nonneg_left (add_nonneg pos (by positivity)))

/-- This finite estimate also applies with zero-length companion roots. -/
theorem multi_exact (hn : 64 ≤ n) (mem : n ∈ ns) (hd : 0 ≤ D) :
    1/2 - (4*(1+D+(ns.length:ℝ))/√(↑(n/32:ℕ):ℝ) + 1024/n) ≤
    multi ns (fun t => if (ns.sum:ℝ)/2+D ≤ t then 1 else 0) := by
  have e := reserve_mono ns (fun z hz sz => conditional hn hd z hz sz)
  simp only [reserve_const,reserve_add,reserve_mul] at e
  have p := mul_le_mul_of_nonneg_left (reserve_lead ns)
    (show 0 ≤ 4/√(↑(n/32:ℕ):ℝ)*(1/2) by positivity)
  have a := mul_le_mul_of_nonneg_left (reserve_loss mem) (show 0 ≤ 1024/(n:ℝ)^2 by positivity)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [show 1024/(n:ℝ)^2*n=1024/n by field_simp] at a
  rw [multi_eq,mul_comm 4, mul_div_assoc]
  linarith only [e,p,a]

theorem multi_lower (hx : 1024 ≤ x) (hn : x/16 ≤ (n:ℝ)) (mem : n ∈ ns) (hd : 1 ≤ D) :
    1/2 - 4000*((D+(ns.length:ℝ))/√x) ≤
    multi ns (fun t => if (ns.sum:ℝ)/2+D ≤ t then 1 else 0) := by
  have large : 64 ≤ n := by exact_mod_cast (show (64:ℝ) ≤ n by linarith)
  have np : 0 < (n:ℝ) := by linarith
  have xp : 0 < x := by linarith
  have dp : 0 < D := by linarith
  have kp : 0 < (↑(n/32:ℕ):ℝ) := by exact_mod_cast (show 0<n/32 by omega)
  have s : √x ≤ 32*√(↑(n/32:ℕ):ℝ) := by
    have room : (n:ℝ) ≤ 64*(↑(n/32:ℕ):ℝ) := by exact_mod_cast (show n ≤ 64*(n/32) by omega)
    have e : x ≤ 1024*(↑(n/32:ℕ):ℝ) := by linarith
    apply (sqrt_le_sqrt e).trans
    rw [sqrt_mul (by norm_num),show √(1024:ℝ)=32 by
      rw [show (1024:ℝ)=32^2 by norm_num,sqrt_sq (by norm_num)]]
  have l : 1 ≤ D+(ns.length:ℝ) := hd.trans (le_add_of_nonneg_right (by positivity))
  have a : 4*(1+D+(ns.length:ℝ))/√(↑(n/32:ℕ):ℝ) ≤ 256*((D+(ns.length:ℝ))/√x) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left s (by
            positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have b : 1024/(n:ℝ) ≤ 512*((D+(ns.length:ℝ))/√x) := by
    rw [←mul_div_assoc,div_le_div_iff₀ np (by positivity)]
    have p : 32*√x ≤ x := by nlinarith only [sqrt_nonneg x,sq_sqrt xp.le,hx]
    linarith only [p,hn,mul_le_mul_of_nonneg_right l np.le]
  have m := multi_exact large mem (show 0 ≤ D by linarith)
  linarith only [m,a,b,show 0 < 1024/(n:ℝ) by positivity]

end ThinMatmul.Border.Occupancy
end
