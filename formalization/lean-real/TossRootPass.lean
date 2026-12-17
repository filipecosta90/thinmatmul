import TossRootAlarm

/-! Translate the exponential tests into the simultaneous algebraic
constraints on the three actual credits and the pre-pair occupation. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}

variable {d : ℝ} {p : Data}

theorem factor_ge (hd : 0<δ) (lo : δ≤σ) (hi : σ≤1-δ) :
    1024 ≤ factor δ := by
  unfold factor
  rw [le_div_iff₀ (by positivity)]
  nlinarith [show δ≤1 by linarith]

theorem drift_rates (hd : 0<δ) (lo : δ≤σ) (hi : σ≤1-δ) :
    δ^2≤σ ∧ δ^2≤1-σ ∧ δ^2≤σ*(1-σ) ∧ |2*σ-1|≤1 := by
  have u : δ≤1 := by linarith
  have s : δ^2≤δ := by nlinarith
  refine ⟨s.trans lo,s.trans (by linarith),?_,?_⟩
  · rw [sq]
    exact mul_le_mul lo (by linarith) hd.le (hd.le.trans lo)
  rw [abs_le]
  constructor <;> linarith

theorem absorb (hd : 0<δ) (len : 0≤d) (hl : 0≤L) :
    2*radius L d ≤ slope δ*d + factor δ*L := by
  have v := Real.sq_sqrt (mul_nonneg len hl)
  have r := sq_nonneg (δ^2*d - 2048*√(d*L))
  unfold radius slope factor
  rcases eq_or_lt_of_le len with rfl|u
  · simp only [mul_zero,zero_mul,Real.sqrt_zero,zero_add]
    positivity
  apply le_of_mul_le_mul_left _ (show 0<δ^2*d by positivity)
  have e : δ^2*d*(4194304/δ^2*L) = 4194304*√(d*L)^2 := by
    rw [v]; field_simp
  rw [mul_add (δ^2*d),e]
  nlinarith only [r,sq_nonneg (√(d*L))]

theorem Calm.growth (h : Calm σ L d p) (hd : 0<δ) (lo : δ≤σ) (hi : σ≤1-δ)
    (len : 0≤d) (hl : 0≤L) :
    let floor := slope δ*d - factor δ*L
    floor ≤ p.x ∧ floor ≤ p.z ∧ floor ≤ d-p.z := by
  obtain ⟨a,b,c,v⟩ := drift_rates hd lo hi
  have t := mul_le_mul v h.side (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at t
  have u := abs_le.mp h.side
  have w := (abs_le.mp h.width).1
  have m := absorb hd len hl
  have z := (abs_le.mp t).2
  simp only [value] at u w z
  unfold slope at m ⊢
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linarith only [m,w,z,mul_le_mul_of_nonneg_right c len]
  · linarith only [m,u,radius_nonneg L d,mul_le_mul_of_nonneg_right a len]
  · linarith only [m,u,radius_nonneg L d,mul_le_mul_of_nonneg_right b len]
where
  radius_nonneg (L d : ℝ) : 0≤radius L d := by unfold radius; positivity

theorem Calm.close (h : Calm σ L d p) (hd : 0<δ) (lo : δ≤σ) (hi : σ≤1-δ) :
    |p.z-σ*d| + |p.u-d/2| ≤ factor δ*√(d*L) := by
  have e : κ σ*(p.u-d/2) = value σ .width d p - value σ .residual d p := by
    unfold value κ; ring
  have charge : κ σ*|p.u-d/2| ≤ radius L d + radius L d := by
    rw [← abs_of_nonneg (kappa_range (hd.le.trans lo) (by linarith)).1, ← abs_mul,e]
    exact (abs_sub _ _).trans (add_le_add h.width h.residual)
  have bounded : δ^2 * |p.u-d/2| ≤ radius L d := by
    have k := (drift_rates hd lo hi).2.2.1
    unfold κ at charge
    linarith only [charge,mul_le_mul_of_nonneg_right k (abs_nonneg (p.u-d/2))]
  have z : |p.z-σ*d| ≤ radius L d := h.side
  have ds : δ^2 ≤ 1 := (drift_rates hd lo hi).1.trans (by linarith)
  have m := mul_le_mul ds z (abs_nonneg _) zero_le_one
  unfold factor
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold radius at bounded m
  linarith only [bounded,m,Real.sqrt_nonneg (d*L)]

end
end ThinMatmul.Border.Tail.Toss.Root
