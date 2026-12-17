import OcFairCore

/-! Anti-concentration for a weighted sum of fair bits, with no
restriction on the signs or sizes of the remaining coefficients. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Real

theorem fair_symm (ws : List ℝ) (F : ℝ → ℝ) :
    fair ws (fun u => F (ws.sum-u)) = fair ws F := by
  induction ws generalizing F with
  | nil => simp [fair]
  | cons w ws ih =>
    rw [fair,fair,List.sum_cons]
    simp only [show ∀ x : ℝ, w+ws.sum-(w+x)=ws.sum-x by intro;ring,
      show ∀ x : ℝ, w+ws.sum-x=w+(ws.sum-x) by intro;ring]
    rw [ih (fun x => F (w+x)),ih F,add_comm]

private theorem whole_interval (ws : List ℝ) (a : ℝ) {k : ℕ} (hk : 0<k)
    (many : k ≤ heavy ws) (n : ℕ) :
    fair ws (fun x => if a ≤ x ∧ x < a+n then 1 else 0) ≤ n/Real.sqrt k := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero,zero_div]
    exact le_trans (fair_mono ws (G:=fun _ => 0) (by intro;split <;> linarith))
      (fair_const ws 0).le
  | succ n ih =>
    have h := add_le_add ih (unit_interval ws (a+n) hk many)
    rw [← fair_add,← add_div, ← Nat.cast_succ] at h
    exact le_trans (fair_mono ws (by intro;push_cast; split_ifs <;> grind)) h

theorem interval (ws : List ℝ) (a : ℝ) {k : ℕ} (hk : 0<k)
    (many : k ≤ heavy ws) {D : ℝ} (hd : 0 ≤ D) :
    fair ws (fun x => if a ≤ x ∧ x < a+D then 1 else 0) ≤ (1+D)/Real.sqrt k := by
  have hc := Nat.le_ceil D
  refine (le_trans (fair_mono ws ?_) (whole_interval ws a hk many ⌈D⌉₊)).trans ?_
  · intro;split_ifs <;> grind
  · exact div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hd]) (sqrt_nonneg _)

theorem half (ws : List ℝ) {k : ℕ} (hk : 0<k) (many : k≤heavy ws) {D : ℝ} (hd : 0≤D) :
    1/2 - 4*(1+D)/Real.sqrt k ≤ fair ws (fun u => if ws.sum/2 + D ≤ u then 1 else 0) := by
  let F := fun u : ℝ => if ws.sum/2 + D ≤ u then (1:ℝ) else 0
  let G := fun u : ℝ => if ws.sum/2-D ≤ u ∧ u < ws.sum/2-D+2*D then (1:ℝ) else 0
  have p := fair_mono ws (F:=fun _ => 1) (G:=fun u => F u + F (ws.sum-u) + G u) (by
    intro x;unfold F G;split_ifs <;> grind)
  rw [fair_const,fair_add,fair_add,fair_symm] at p
  have g : fair ws G ≤ (1+2*D)/Real.sqrt k := interval ws _ hk many (by positivity)
  have h : (1+2*D)/Real.sqrt k ≤ 2*(4*(1+D)/Real.sqrt k) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)
  change _ ≤ fair ws F
  linarith

end ThinMatmul.Border.Occupancy
end
