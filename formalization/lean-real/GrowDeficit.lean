import GrowTopDef
import OcLowerTail

/-! At a positive deficit the same window recovers almost the full area. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Grow
open Rate (ell)
open Real
universe u

theorem Window.deficit {δ H x y U b : ℝ} (w : Window.{u} δ H x y)
    (hd : 0 < δ) (hx : 1024 ≤ y) (hp : 1 ≤ H) (up : U ≤ y)
    (big : 4096*H*(ell x:ℝ)^3 ≤ U) (xl : y ≤ x)
    (b1 : 1/x ≤ b) (b2 : b ≤ 1/6)
    (b3 : exp (-(U^2/(65536*y))) + 42*(ell x:ℝ)/x ≤ b) :
    ∀ ρ : ℝ, 2*δ ≤ ρ → ρ ≤ 1-2*δ → ∀ (K : Type u) [Field K],
      Bound K ρ y (-U) (1+64*b) := by
  obtain ⟨ns,len,sum,_,use⟩ := w
  have hl : 1 ≤ (ell x:ℝ) := by
    have pos : 0 < ell x := Nat.ceil_pos.mpr
      (logb_pos (by norm_num) (by linarith : 1 < 2+x))
    exact_mod_cast pos
  have cost : (ell x:ℝ) ≤ H*(ell x:ℝ)^3 := by
    calc
      _ = 1*(ell x:ℝ)^1 := by ring
      _ ≤ _ := mul_le_mul hp (pow_le_pow_right₀ hl (by decide : 1 ≤ 3))
        (by positivity) (by linarith)
  have nonneg : 0 ≤ U := by linarith only [hl,cost,big]
  have enough : 128*(ns.length:ℝ) ≤ U := by linarith only [len,hl,cost,big]
  have tail := Occupancy.multi_tail (by linarith : 0 < y) sum nonneg up enough
  intro ρ lo hi
  apply use (q:=1) (B:=-U/2) le_rfl (by norm_num) b1 b2 _ ρ lo hi
  · have k := (Tail.Toss.kappa_range (ρ:=ρ) (by linarith) (by linarith)).2
    linarith only [mul_le_mul_of_nonneg_right k nonneg,big,nonneg]
  · rw [div_one,neg_div,← sub_eq_add_neg]
    linarith only [tail,b3]

end ThinMatmul.Border.Grow
end
