import RefreshCode
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
variable {Z : Fin 3 → ℝ} {o : Fin 3} {ts us : List ℝ} {w₀ : Path}

def unitTime (k : ℕ) := (1:ℝ)/k
def cell (k : ℕ) (ts : List ℝ) :=
  unitTime k ≤ spanTime ts ∧ spanTime ts ≤ unitTime k+(unitTime k)^2

def price (k : ℕ) (Z : Fin 3 → ℝ) : Flag → ℝ
  | none => (1-unitTime k)*(1-2*(unitTime k)^2)
  | some i => Z i*(unitTime k*(1-unitTime k))

theorem price_nonneg (hk : 2 ≤ k) (hz : Valid Z) (u : Flag) : 0 ≤ price k Z u := by
  have p : 0 < unitTime k := (cutRate hk).1
  have q : unitTime k ≤ 1/2 := (cutRate hk).2
  cases u with
  | none => exact mul_nonneg (by linarith : 0 ≤ 1-unitTime k) (by nlinarith : 0 ≤ 1-2*(unitTime k)^2)
  | some i => exact mul_nonneg (hz.1 i) (mul_nonneg p.le (by linarith : 0 ≤ 1-unitTime k))

theorem skip_price (hk : 2 ≤ k) (h : cell k ts) :
    (1-unitTime k)*(1-2*(unitTime k)^2) ≤ exp (-spanTime ts) := by
  have q : unitTime k ≤ 1/2 := (cutRate hk).2
  linarith [h.2,Real.add_one_le_exp (-spanTime ts),
    mul_le_mul_of_nonneg_right q (sq_nonneg (unitTime k))]

theorem hit_price (hk : 2 ≤ k) (h : cell k ts) :
    unitTime k*(1-unitTime k) ≤ 1-exp (-spanTime ts) := by
  have p : 0 < unitTime k := (cutRate hk).1
  have m : 1+unitTime k ≤ exp (spanTime ts) := by
    linarith [h.1,Real.add_one_le_exp (spanTime ts)]
  have e : exp (-spanTime ts) ≤ 1/(1+unitTime k) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) m
  have f : 1/(1+unitTime k) ≤ 1-unitTime k*(1-unitTime k) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_pos p 3]
  linarith

theorem flag_price (hk : 2 ≤ k) (hz : Valid Z) (ht : Ready ts)
    (h : cell k ts) (u : Flag) :
    price k Z u ≤ expect Z ts (fun w => flag (lastFlag w=u)) := by
  have e := eval_flag hz ht (fun x => flag (x=u))
  rw [e]
  cases u with
  | none =>
    simpa [average,flag,price] using skip_price hk h
  | some i =>
    have eq : average Z (fun x => flag (x=some i)) = Z i := by
      simp [average,flag]
    rw [eq,flag_false (by simp),mul_zero,zero_add,price,mul_comm (Z i)]
    exact mul_le_mul_of_nonneg_right (hit_price hk h) (hz.1 i)

end
end ThinMatmul.Border.Refresh
