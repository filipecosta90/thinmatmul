import RefreshWeight
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}

theorem sort (s : List (Fin 3)) :
    s.Perm (ordered (s.count 0) (s.count 1) (s.count 2)) := by
  rw [List.perm_iff_count]
  intro i
  fin_cases i <;> norm_num [ordered,List.count_replicate]

theorem block_price (hk : 2 ≤ k) (len : s.length ≤ k) :
    1 ≤ (4*(k:ℝ)^3)^3*((boxes k s).card * fee k s.length) := by
  let a := s.count 0
  let b := s.count 1
  let c := s.count 2
  have ord : s.Perm (ordered a b c) := sort s
  have e : s.length = a+b+c := by simpa [ordered,add_assoc] using ord.length_eq
  have h₁ := row_price hk (by omega : a ≤ k)
  have h₂ := row_price hk (by omega : b ≤ k)
  have h₃ := row_price hk (by omega : c ≤ k)
  have b₁ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃
  have f : ((rows (k*a) a).card:ℝ)*(rows (k*b) b).card*(rows (k*c) c).card ≤
      (boxes k s).card := by exact_mod_cast all_colors k ord
  apply le_trans b₁
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f
    (fee_pos hk _).le) (by positivity))
  rw [e,append_fee,append_fee]
  exact le_of_eq (by ring)

end
end ThinMatmul.Border.Refresh
