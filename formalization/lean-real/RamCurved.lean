import RamBoundary
import StraightFinal

/-! A compact family of fixed shapes shares the same Word RAM error
constant. The three legs may be in any order. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


open Filter

theorem time_curved (ht : 0 < t) (Z : ℕ) (hc : 1 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x : ℝ in atTop, ∀ s : Aspect.Size, s.a+s.b ≤ R →
      ∀ p q r : ℝ, [p,q,r].Perm [s.a,s.b,s.c] →
        Timed t Z p q r x (s.x+M*(logb 2 x/x)^(2/5:ℝ)) := by
  obtain ⟨D,_,h⟩ := Aspect.all_dimensions
  let B := (1+2*R)*(t:ℝ)^(2/5:ℝ)
  have rp : 0 < R := by linarith
  refine ⟨|D| * B,by unfold B; positivity,?_⟩
  filter_upwards [(smaller_scale ht).eventually (eventually_ge_atTop (R+2))]
    with x hx
  intro s big p q r perm
  have py : 0 < x/t := by linarith
  have raised := perm.map (fun v => v*(x/t))
  obtain ⟨P,ok,w⟩ := h (s.scale (x/t) py) _ _ _ raised
  apply time_scaled ht Z
  refine ⟨P,ok,w.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  rw [Aspect.homogeneous,add_mul s.x]
  apply add_le_add_right
  calc
    _ ≤ |D| * (1+(s.scale (x/t) py).err) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [(s.scale (x/t) py).err_nonneg])
    _ ≤ |D| * ((1+2*R)*(logb 2 (x/t)/(x/t))^(2/5:ℝ)*(x/t)) :=
      mul_le_mul_of_nonneg_left (Aspect.err_scaled s py hc big hx) (abs_nonneg _)
    _ ≤ |D| * ((1+2*R)*((t:ℝ)^(2/5:ℝ)*(logb 2 x/x)^(2/5:ℝ))*(x/t)) := by
      have v := scaled_log (y:=2/5) ht (by linarith : 2 ≤ x/t) (by norm_num)
      gcongr
    _ = _ := by unfold B; ring

end
end ThinMatmul.WordRAM
