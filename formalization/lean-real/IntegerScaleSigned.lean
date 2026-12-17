import IntegerScaleSelection
import IntegerScaleThree

/-! Exactly one tilt is requested at the first stage. The same
arithmetic width test selects its cost proof. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Cascade ShortListScale BudgetTransfer Real
noncomputable section
variable {A C K δ : ℝ} {a b w L D N H j m W : ℕ}

def fee (H j m : ℕ) : ℝ :=
  max (3+2*(3*(j:ℝ)*Φ j)) (widening H m * shapeCost ((H:ℝ)+j+1))

theorem chosen_cost {x : ℝ} (area : vol x = W) (wp : 0 < W) (hx : 0 ≤ x)
    (r : Uniform δ A C K L D H N)
    (hd : 0 < δ) (lo : δ ≤ ratio a b) (hi : ratio a b ≤ 1-δ)
    (h : w*(a+b)<a*b) (hj : 513 ≤ j) (nj : N ≤ j)
    (large : enough j W) (fits : m^2 ≤ j) (pay : (H:ℝ) ≤ 4*δ^2*m) :
    let n := select H j a b w W
    let M := tilt H m a b w n
    let ε := loss a b w
    let B := (H:ℝ)+j+1
    let ρ := ratio a b
    Nonempty (Plan a b W L D n M A C K x) ∧
      Below ρ x ε (savingDen B) (fee H j m * penalty ε) := by
  intro n M ε B ρ
  obtain ⟨p,he,hk,_⟩ := loss_pos h
  have hu : ε ≤ 1 := hk.trans (by unfold κ; nlinarith [sq_nonneg (ratio a b-1/2)])
  have ha : (1:ℝ) ≤ H := by linarith only [r.bounds.scale,r.fee]
  have hb : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨ge,room,size',check⟩ := selected area wp H h large
  have hm : M^2 ≤ n := by
    unfold M tilt
    split
    · simp
    exact fits.trans ge
  obtain ⟨plan⟩ := r.plan (nj.trans ge) p wp area lo hi room hm
  refine ⟨⟨plan⟩,?_⟩
  obtain ⟨hn,hs,hc⟩ := r.levels n (nj.trans ge)
  have out : Signed a b n (depth L D n W) M H x :=
    plan.signed hd lo hi hn.1 hs.1 hc.1 r.bounds r.fee
  have discount := plan.first.low
  have high := plan.first.high
  have np : 0 < n := by have := hn.1; omega
  have price : widening H m * (shapeCost B * penalty ε) ≤ fee H j m * penalty ε := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans (penalty_one he hu))
  have sc := penalty_bound (hj.trans ge) he hu hb size'
  have save := savings he hb hx np size' discount
  by_cases test' : (H:ℝ) ≤ ε*n
  · have mz : M = 0 := ite_eq_left ((test h H n).mpr test')
    rw [mz] at out
    obtain ⟨c,hc,P,ok,cost,wide⟩ := out
    refine margin_cost ha hx np high test' (le_trans ?_ price) save hc ok cost wide
    apply mul_le_mul _ sc (Nat.cast_nonneg _) _
    · unfold widening
      linarith [mul_nonneg (zero_le_one.trans ha) (Nat.cast_nonneg (α:=ℝ) m)]
    · unfold widening; positivity
  · have mz : M = m := ite_eq_right (mt (test h H n).mp test')
    rw [mz] at out
    rw [mz] at hm
    obtain ⟨next,top⟩ := check.resolve_left test'
    obtain ⟨c,hc,P,ok,cost,wide⟩ := out
    have width : (H:ℝ) ≤ 2*κ ρ*m := by
      apply pay.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change 4*δ^2 ≤ 2*κ (ratio a b)
      unfold κ
      nlinarith [mul_le_mul lo (show δ ≤ 1-ratio a b by linarith) hd.le (hd.le.trans lo)]
    have count : (depth L D n W:ℝ) ≤ 6*(Φ (n+1):ℝ) := by
      apply high.trans
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
      have np : (1:ℝ) ≤ n := by exact_mod_cast np
      linarith only [top,mul_le_mul_of_nonneg_right np (Nat.cast_nonneg (α:=ℝ) (Φ (n+1)))]
    have near := penalty_bound (show 513 ≤ n+1 by have := hn.1; omega) he hu hb
      (by push_cast; exact next)
    have bp : 0 < B := zero_lt_one.trans_le hb
    have hs : 0 ≤ ε^3/savingDen B*x := by unfold savingDen; positivity
    exact widened ha he hx np hm width (count.trans (mul_le_mul_of_nonneg_left near
      (by norm_num))) sc price hs save hc ok cost wide

end
end ThinMatmul.IntegerScale
