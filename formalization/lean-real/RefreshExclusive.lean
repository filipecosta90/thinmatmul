import RefreshDiscount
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

theorem usual (h : s ∈ typical Z m) : s.length=m ∧ matchesCount Z m s := by
  classical
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  exact ⟨word_length a,b⟩

theorem exclusive {F : ℝ} (non : 0 ≤ F)
    (success : ∀ s ∈ typical Z m, ∀ l ∈ boxes k s, u = encode s l → F=1) :
    (∑ s ∈ typical Z m, ∑ l ∈ boxes k s, flag (u=encode s l)) ≤ F := by
  classical
  by_cases e : ∃ s ∈ typical Z m, ∃ l ∈ boxes k s, u=encode s l
  · obtain ⟨s,h,l,p,q⟩ := e
    rw [success s h l p q,Finset.sum_eq_single_of_mem s h]
    · rw [Finset.sum_eq_single_of_mem l p,flag_true q]
      intro r g ne
      exact flag_false fun f => ne (identify k g p (f.symm.trans q)).2
    intro t _ ne
    apply Finset.sum_eq_zero
    intro r g
    exact flag_false fun f => ne (identify k g p (f.symm.trans q)).1
  · apply le_trans _ non
    exact le_of_eq (Finset.sum_eq_zero fun t v =>
      Finset.sum_eq_zero fun r g => flag_false fun f => e ⟨t,v,r,g,f⟩)

def hasCode (B : List (List ℝ)) (k m : ℕ) (Z : Fin 3 → ℝ) (w : Path) :=
  ∑ s ∈ typical Z m, ∑ l ∈ boxes k s, flag (skim B w=encode s l)

theorem from_codes (hk : 2 ≤ k) (hz : Valid Z) (ht : Ready (B.flatten++L))
    (cells : ∀ t ∈ B, cell k t) (len : B.length=k*m) (cap : 16*m ≤ k) :
    (∑ s ∈ typical Z m, wordProb Z s*(1/2)) ≤
    (4*(k:ℝ)^3)^3 * expect Z (B.flatten++L) (hasCode B k m Z) := by
  unfold hasCode
  rw [expect_sum hz _ _ (fun s w => ∑ l ∈ boxes k s, flag (skim B w=encode s l)),Finset.mul_sum]
  refine Finset.sum_le_sum fun s h => ?_
  have e := (usual h).1
  have a := block_price hk (s:=s) (by omega)
  rw [e] at a
  have f : 0 ≤ wordProb Z s*(1/2) := mul_nonneg (positive_word hz s) (by norm_num)
  rw [expect_sum hz _ _ (fun l w => flag (skim B w=encode s l))]
  calc
    _ ≤ (4*(k:ℝ)^3)^3 * ((boxes k s).card*fee k m) * (wordProb Z s*(1/2)) :=
      le_mul_of_one_le_left f a
    _ = (4*(k:ℝ)^3)^3 * (∑ _l ∈ boxes k s, wordProb Z s*fee k m*(1/2)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ p => exact_price hk hz ht cells len cap e p) (by positivity)

end
end ThinMatmul.Border.Refresh
