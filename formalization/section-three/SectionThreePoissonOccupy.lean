import SectionThreeContinuous
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! Apply the continuous occupation estimate to the prescribed rates.
The mesh is used only to compare with the left endpoint of each step. -/
variable {r ℓ : ℕ}

theorem occupy (hz : Valid Z) (hl : 100≤ℓ) (hr : r=2^(100*ℓ))
    (hn : ℓ^2 ≤ n) (upper : n≤2^ℓ) (q : StepRange r ts) (time : spanTime ts=n*log 2) :
    (2:ℝ)^(-(16*(ℓ:ℝ))) ≤ ∑ o, Z o * expect Z ts (onTime Z n ts o) := by
  obtain ⟨two,le⟩ := refresh_large hl hr upper
  have ht := q.ready two
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have small (u) (a : u∈ts) : -log (1-u) ≤ 2/(r:ℝ) := by
    refine (mark_span (ht u a).1 (ht u a).2).trans ?_
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (q u a).2 (by norm_num : (0:ℝ)≤2)
  have big : 200 ≤ (n:ℝ) := by
    exact_mod_cast (show 200 ≤ n from (by norm_num : 200 ≤ (100:ℕ)^2).trans
      ((Nat.pow_le_pow_left hl 2).trans hn))
  have high : 100 ≤ spanTime ts := by
    rw [time]
    nlinarith [log_two_window.1]
  have bound : spanTime ts ≤ n := by
    rw [time]
    exact mul_le_of_le_one_right (by positivity) log_two_window.2
  have cost : (2*spanTime ts)*(2/(r:ℝ)) ≤ 5 := by
    rw [←mul_div_assoc,div_le_iff₀ rp]
    linarith [show (n:ℝ) ≤ r by exact_mod_cast le]
  have p := occupation_probability hz ht (by positivity) small cost time high
  apply le_of_mul_le_mul_left _ (show 0 < (2*(2*spanTime ts+1))^2 by positivity)
  refine le_trans ?_ p
  have top : spanTime ts ≤ (2:ℝ)^ℓ := bound.trans (by exact_mod_cast upper)
  have expr : (2:ℝ)^(16*(ℓ:ℝ)) = ((2:ℝ)^ℓ)^14*((2:ℝ)^ℓ)^2 := by
    rw [←pow_add,←pow_mul,mul_comm ℓ,show 14+2 = (16:ℕ) by rfl,←rpow_natCast,Nat.cast_mul]
    norm_num
  rw [rpow_neg (by norm_num : (0:ℝ)≤2),expr,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (6*(2:ℝ)^ℓ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 1/2*(72*((2:ℝ)^ℓ)^2) := by ring
    _ ≤ _ := by
      have l : (72:ℝ) ≤ ((2:ℝ)^ℓ)^14 :=
        (by norm_num : (72:ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      gcongr

end
end ThinMatmul.Border.Refresh.Poisson
