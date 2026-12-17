import RefreshFee
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
variable {Z : Fin 3 → ℝ} {o : Fin 3} {ts us : List ℝ} {w₀ : Path}
variable {B : List (List ℝ)} {u : List Flag} {L : List ℝ}

theorem retain (hk : 2 ≤ k) (cap : 16*m ≤ k) :
    1/2 ≤ (1-unitTime k)^m * (1-2*unitTime k^2)^((k-1)*m) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have p : 0 < unitTime k := (cutRate hk).1
  have q : unitTime k ≤ 1/2 := (cutRate hk).2
  have c : 16*(m:ℝ) ≤ k := by exact_mod_cast cap
  have y : (m:ℝ)*unitTime k ≤ 1/16 := by
    unfold unitTime
    rw [← mul_div_assoc,div_le_iff₀ kp]
    linarith
  have z : (↑((k-1)*m):ℝ)*(2*unitTime k^2) ≤ 1/8 := by
    calc
      _ ≤ (k:ℝ)*m*(2*unitTime k^2) := by
        gcongr
        exact_mod_cast (show (k-1)*m ≤ k*m by gcongr;omega)
      _ = 2*((m:ℝ)*unitTime k) := by unfold unitTime;field_simp
      _ ≤ _ := by linarith
  have a : 3/4 ≤ (1-unitTime k)^m := by
    exact le_trans (by linarith) (bernoulli (by linarith : unitTime k ≤ 1) m)
  have b : 3/4 ≤ (1-2*unitTime k^2)^((k-1)*m) := by
    exact le_trans (by linarith) (bernoulli (by nlinarith : 2*unitTime k^2 ≤ 1) _)
  nlinarith [mul_le_mul a b (by norm_num) (by linarith)]

theorem exact_price (hk : 2 ≤ k) (hz : Valid Z) (ht : Ready (B.flatten++L))
    (cells : ∀ t ∈ B, cell k t) (len : B.length=k*m)
    (cap : 16*m ≤ k) (size : s.length=m) (h : l ∈ boxes k s) :
    wordProb Z s*fee k m*(1/2) ≤
      expect Z (B.flatten++L) (fun w => flag (skim B w=encode s l)) := by
  obtain ⟨le,su,po⟩ := row_iff.mp (Finset.mem_filter.mp h).1
  have e := (decode le po).2.2.trans su
  rw [size,← len] at e
  apply le_trans _ (read_price hk hz ht cells e)
  rw [encode_row Z h,size]
  exact mul_le_mul_of_nonneg_left (retain hk cap)
    (mul_nonneg (positive_word hz _) (fee_pos hk _).le)

end
end ThinMatmul.Border.Refresh
