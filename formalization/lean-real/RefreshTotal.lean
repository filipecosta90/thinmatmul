import RefreshExclusive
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

theorem priced_paths (hk : 2 ≤ k) (hz : Valid Z) (ht : Ready (B.flatten++L))
    (cells : ∀ t ∈ B, cell k t) (len : B.length=k*m) (cap : 16*m ≤ k) :
    1/2 ≤ (2*((m:ℝ)+1))^2 * (4*(k:ℝ)^3)^3 *
      expect Z (B.flatten++L) (hasCode B k m Z) := by
  have e := from_codes hk hz ht cells len cap
  rw [← Finset.sum_mul] at e
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by norm_num) (normal_words hz m)

theorem by_codes (hz : Valid Z) (ht : Ready (B.flatten++L))
    (hk : 2 ≤ k) (cap : 16*m ≤ k) (len : B.length=k*m)
    (cells : ∀ u ∈ B, cell k u)
    (cert : ∀ (o : Fin 3) (w : Path) (s : List (Fin 3)) (l : List ℕ),
      w.length=(B.flatten++L).length → matchesCount Z m s → s.length=m → l ∈ boxes k s →
      skim B w=encode s l → onTime Z n (B.flatten++L) o w=1) :
    1/2 ≤ (2*((m:ℝ)+1))^2 * (4*(k:ℝ)^3)^3 *
      (∑ o, Z o * expect Z (B.flatten++L) (onTime Z n (B.flatten++L) o)) := by
  have h (o : Fin 3) :
      expect Z (B.flatten++L) (hasCode B k m Z) ≤
      expect Z (B.flatten++L) (onTime Z n (B.flatten++L) o) := by
    refine expect_mono hz ht (fun w hw => ?_)
    apply exclusive
    · unfold onTime
      split <;> norm_num
    intro s hs l hl z
    exact cert o w s l hw (usual hs).2 (usual hs).1 hl z
  apply (priced_paths hk hz ht cells len cap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (hz.1 i))
  rw [← Finset.sum_mul,hz.2,one_mul] at p
  exact p

end
end ThinMatmul.Border.Refresh
