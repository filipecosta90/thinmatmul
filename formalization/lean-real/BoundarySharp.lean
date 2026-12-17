import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The rounded gain and the leading coefficient in companion Corollary S1.3

The estimates use the width and work budgets of the one-step lemma.
They keep the ceiling even in the transition regime. All logs, scales
and costs here are real, while the gain parameter is a natural number.
-/
namespace ThinMatmul.SharpBoundary
open Filter Topology
noncomputable section

def raw (A κ Δ n x q : ℝ) : ℝ := (Δ+(A+1)/n)*x/(2*κ*q)
def gain (A κ Δ n x q : ℝ) : ℕ := ⌈raw A κ Δ n x q⌉₊

structure Inputs (A κ Δ n x q : ℝ) : Prop where
  hA : 0 ≤ A
  hk : 0 < κ
  hd : 0 ≤ Δ
  hn : 0 < n
  hx : 0 < x
  hq : 0 < q

variable {A κ Δ n x q : ℝ}

theorem rounding (p : Inputs A κ Δ n x q) :
    1 ≤ gain A κ Δ n x q ∧
    raw A κ Δ n x q ≤ (gain A κ Δ n x q : ℝ) ∧
    (gain A κ Δ n x q : ℝ) ≤ raw A κ Δ n x q + 1 := by
  obtain ⟨_,_,_,_,_,_⟩ := p
  have pos : 0 < raw A κ Δ n x q := by unfold raw; positivity
  exact ⟨Nat.ceil_pos.mpr pos, Nat.le_ceil _, (Nat.ceil_lt_add_one pos.le).le⟩

theorem width (p : Inputs A κ Δ n x q) :
    (κ+Δ)*x+x/n ≤ κ*x + 2*κ*(gain A κ Δ n x q : ℝ)*q - A*x/n := by
  have h := (div_le_iff₀ (show 0 < 2*κ*q from mul_pos (by have := p.hk; positivity) p.hq)).mp
    (rounding p).2.1
  rw [add_mul, div_mul_eq_mul_div] at h
  rw [add_mul A, one_mul, add_div] at h
  linarith

/-- For large n the ratio nq/x exceeds 3/4. -/
theorem gain_bound (p : Inputs A κ Δ n x q) (ratio : 3*x ≤ 4*n*q) :
    (gain A κ Δ n x q : ℝ) ≤ (2/(3*κ))*(Δ*n+(A+1)) + 1 := by
  apply (rounding p).2.2.trans
  apply add_le_add_left
  obtain ⟨ha,hk,hd,hn,hx,hq⟩ := p
  unfold raw
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ratio (show 0 ≤ Δ*n+(A+1) by positivity)]

theorem admissible (p : Inputs A κ Δ n x q) (ratio : 3*x ≤ 4*n*q)
    (small : Δ*Real.sqrt n ≤ κ) (big : 6 ≤ Real.sqrt n)
    (slack : 4*(A+1) ≤ κ*Real.sqrt n) :
    1 ≤ gain A κ Δ n x q ∧ (gain A κ Δ n x q : ℝ)^2 ≤ n := by
  have hk := p.hk
  have sq := Real.sq_sqrt p.hn.le
  have hdn : Δ*n ≤ κ*Real.sqrt n := by
    have r := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg n)
    rwa [mul_assoc Δ, Real.mul_self_sqrt p.hn.le] at r
  have upper : (gain A κ Δ n x q : ℝ) ≤ Real.sqrt n := by
    apply (gain_bound p ratio).trans
    field_simp
    nlinarith
  exact ⟨(rounding p).1, (pow_le_pow_left₀ (by positivity) upper 2).trans_eq sq⟩

theorem normalized (p : Inputs A κ Δ n x q) (d : 0 < Δ) :
    raw A κ Δ n x q / (n*Δ) =
    (1+(A+1)*(1/(n*Δ))) / (2*κ*(n*q/x)) := by
  obtain ⟨_,hk,_,hn,hx,hq⟩ := p
  unfold raw
  field_simp

section Limits
variable {d n' x' q' ξ : ℕ → ℝ}

theorem small_inverse (C : ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hξ : Tendsto (fun i => ξ i/d i) atTop (𝓝 0))
    (pos : ∀ᶠ i in atTop, 0 < d i ∧ 0 < n' i)
    (bound : ∀ᶠ i in atTop, 1/n' i ≤ C*(ξ i+(d i)^2)) :
    Tendsto (fun i => 1/(n' i*d i)) atTop (𝓝 0) := by
  have top : Tendsto (fun i => C*(ξ i/d i+d i)) atTop (𝓝 0) := by
    simpa using (hξ.add hd).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) top ?_ ?_
  · filter_upwards [pos] with i hi
    obtain ⟨_,_⟩ := hi
    positivity
  · filter_upwards [pos,bound] with i hi h
    obtain ⟨di,ni⟩ := hi
    convert div_le_div_of_nonneg_right h di.le using 1 <;> field_simp

theorem gain_limit (hk : 0 < κ)
    (ok : ∀ᶠ i in atTop, Inputs A κ (d i) (n' i) (x' i) (q' i) ∧ 0 < d i)
    (small : Tendsto (fun i => 1/(n' i*d i)) atTop (𝓝 0))
    (ratio : Tendsto (fun i => n' i*q' i/x' i) atTop (𝓝 1)) :
    Tendsto (fun i => (gain A κ (d i) (n' i) (x' i) (q' i) : ℝ)/(n' i*d i))
      atTop (𝓝 (1/(2*κ))) := by
  have l : Tendsto (fun i => raw A κ (d i) (n' i) (x' i) (q' i)/(n' i*d i))
      atTop (𝓝 (1/(2*κ))) := by
    have r := ((small.const_mul (A+1)).const_add 1).div
      (ratio.const_mul (2*κ)) (by positivity)
    simp only [mul_zero, add_zero, mul_one] at r
    apply r.congr'
    filter_upwards [ok] with i h
    exact (normalized h.1 h.2).symm
  have u := l.add small
  rw [add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [ok] with i hi
    exact div_le_div_of_nonneg_right (rounding hi.1).2.1 (mul_pos hi.1.hn hi.2).le
  · filter_upwards [ok] with i hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (rounding hi.1).2.2 (mul_pos hi.1.hn hi.2).le


end Limits

def overhead (C : ℝ) (m : ℕ) (n : ℝ) : ℝ :=
  (2*(m:ℝ)^2 + C*(1+m))/n^2

/-- Preserve the coefficient 2 in the log-work term in Lemma I.1. -/
theorem cost {Φ C : ℝ} {m : ℕ} (hn : 0 < n) (hx : 0 < x) (hc : 0 ≤ C)
    (budget : 3*n^2*Φ ≤ x) (scale : n*q ≤ x) :
    (2*(m:ℝ)^2*q/n + C*(Φ+m*q/n))/x ≤ overhead C m n := by
  unfold overhead
  field_simp
  have h₁ := mul_le_mul_of_nonneg_left budget hc
  have h₂ := mul_le_mul_of_nonneg_left scale (show 0 ≤ 2*(m:ℝ)^2 + C*m by positivity)
  linarith [mul_nonneg hc hx.le]

theorem normalized_overhead (C : ℝ) (m : ℕ) (hn : 0 < n) (hd : 0 < Δ) :
    overhead C m n / Δ^2 =
    2*((m:ℝ)/(n*Δ))^2+C*((1/(n*Δ))^2+((m:ℝ)/(n*Δ))*(1/(n*Δ))) := by
  unfold overhead
  field_simp

variable {d n' x' q' ξ : ℕ → ℝ}

/-- Sharp upper envelope, including the ceiling error. Here the two
vanishing ratios express ξ=o(Δ) and q=(1+o(1))x/n together with
the scale bound obtained by maximality of n. -/
theorem coefficient (C D : ℝ) (hk : 0 < κ)
    (ok : ∀ᶠ i in atTop, Inputs A κ (d i) (n' i) (x' i) (q' i) ∧ 0 < d i)
    (hd : Tendsto d atTop (𝓝 0)) (hξ : Tendsto (fun i => ξ i/d i) atTop (𝓝 0))
    (bound : ∀ᶠ i in atTop, 1/n' i ≤ D*(ξ i+(d i)^2))
    (ratio : Tendsto (fun i => n' i*q' i/x' i) atTop (𝓝 1)) :
    Tendsto (fun i => overhead C (gain A κ (d i) (n' i) (x' i) (q' i)) (n' i)/(d i)^2)
      atTop (𝓝 (1/(2*κ^2))) := by
  have inv := small_inverse D hd hξ (ok.mono fun _ h => ⟨h.2, h.1.hn⟩) bound
  have lim := gain_limit hk ok inv ratio
  have result := ((lim.pow 2).const_mul 2).add
    (((inv.pow 2).add (lim.mul inv)).const_mul C)
  rw [show 2*(1/(2*κ))^2+C*(0^2+1/(2*κ)*0) = 1/(2*κ^2) by field_simp; ring] at result
  apply result.congr'
  filter_upwards [ok] with i h
  exact (normalized_overhead _ _ h.1.hn h.2).symm

/-- The coefficient furnished by the pointwise lower bound has the
same limit. The underlying rank inequality is a separate input. -/
theorem lower_coefficient (hk : 0 < κ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => 1/(2*κ*(κ+d i))) atTop (𝓝 (1/(2*κ^2))) := by
  have r := (tendsto_const_nhds (x := (1:ℝ))).div
    ((hd.const_add κ).const_mul (2*κ)) (by positivity)
  simpa only [Pi.div_def,add_zero,sq,mul_assoc] using r


/-- Quantified version of the sharp part of S1.3. The hypotheses on
the scales are independent of the chosen gain. For any tolerance the
same integer gain meets both the I.1 range and the desired budgets. -/
theorem sharp {C ε : ℝ} {Φ : ℕ → ℝ} (D : ℝ) (hk : 0 < κ) (hc : 0 ≤ C)
    (he : 0 < ε) (large : Tendsto n' atTop atTop)
    (ok : ∀ᶠ i in atTop, Inputs A κ (d i) (n' i) (x' i) (q' i) ∧ 0 < d i)
    (hd : Tendsto d atTop (𝓝 0)) (hξ : Tendsto (fun i => ξ i/d i) atTop (𝓝 0))
    (bound : ∀ᶠ i in atTop, 1/n' i ≤ D*(ξ i+(d i)^2))
    (ratio : Tendsto (fun i => n' i*q' i/x' i) atTop (𝓝 1))
    (scales : ∀ᶠ i in atTop, 3*(n' i)^2*Φ i ≤ x' i ∧ n' i*q' i ≤ x' i ∧
      d i*Real.sqrt (n' i) ≤ κ) :
    ∀ᶠ i in atTop, ∃ M : ℕ, 1 ≤ M ∧ (M:ℝ)^2 ≤ n' i ∧
      (κ+d i)*x' i+x' i/n' i ≤ κ*x' i+2*κ*M*q' i-A*x' i/n' i ∧
      (2*(M:ℝ)^2*q' i/n' i + C*(Φ i+M*q' i/n' i))/x' i ≤
        (1/(2*κ^2)+ε)*(d i)^2 := by
  have half := coefficient C D hk ok hd hξ bound ratio
  have root := Real.tendsto_sqrt_atTop.comp large
  filter_upwards [ok, scales, ratio.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)),
    root.eventually (eventually_ge_atTop 6),
    root.eventually (eventually_ge_atTop (4*(A+1)/κ)),
    half.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))]
    with i input bd hr big slack error
  obtain ⟨p,di⟩ := input
  have hq : 3*x' i ≤ 4*n' i*q' i := by
    have h := (lt_div_iff₀ p.hx).mp hr
    linarith
  have hslack : 4*(A+1) ≤ κ*Real.sqrt (n' i) := by
    rw [mul_comm κ]
    exact (div_le_iff₀ hk).mp slack
  obtain ⟨lo,hi⟩ := admissible p hq bd.2.2 big hslack
  refine ⟨_,lo,hi,width p,?_⟩
  exact (cost p.hn p.hx hc bd.1 bd.2.1).trans
    ((div_le_iff₀ (sq_pos_of_pos di)).mp (le_of_lt error))

end
end ThinMatmul.SharpBoundary
