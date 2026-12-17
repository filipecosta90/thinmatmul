import CatalogBase
import TiltRows
import LiveFinish

/-! Round the aspect ratio to one of n+1 grid points. The grid and the
base seeds can be fixed before the power, the panel dimensions or the
integer aspect request are known. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale
namespace Grid
variable {δ ρ : ℝ} {L n C u v : ℕ}

def pick (n u v : ℕ) : Fin (n+1) :=
  ⟨min (n*u/v) n,Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def point (n : ℕ) (j : Fin (n+1)) : ℝ := (j.val:ℝ)/n

theorem pick_spec (hu : u ≤ v) (hv : 0 < v) (hn : 0 < n) :
    point n (pick n u v) ≤ (u:ℝ)/v ∧ (u:ℝ)/v < point n (pick n u v) + 1/n := by
  have ep : (pick n u v).val = n*u/v := by
    apply min_eq_left
    apply (Nat.div_le_iff_le_mul hv).mpr
    have := Nat.mul_le_mul_left n hu
    omega
  have lo := Nat.div_mul_le_self (n*u) v
  have hi := Nat.lt_mul_div_succ (n*u) hv
  unfold point
  rw [ep,← add_div]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_comm (u:ℝ)]
    exact_mod_cast lo
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_comm (u:ℝ),mul_comm _ (v:ℝ)]
    exact_mod_cast hi

def Good (δ : ℝ) (n : ℕ) (j : Fin (n+1)) : Prop :=
  δ/2 ≤ point n j ∧ point n j ≤ 1-δ/2

theorem pick_good (hd : 0 < δ) (hn : 0 < n) (he : 1/(n:ℝ) ≤ δ/2)
    (hv : 0 < v) (lo : δ ≤ (u:ℝ)/v) (hi : (u:ℝ)/v ≤ 1-δ) :
    Good δ n (pick n u v) ∧ |point n (pick n u v) - (u:ℝ)/v| ≤ 1/n := by
  have hu : u ≤ v := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ)<v)).mp (hi.trans (show 1-δ ≤ 1 by linarith))
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨a,b⟩ := pick_spec hu hv hn
  refine ⟨⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem supply (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ C N : ℕ, ∀ n ≥ N, 513 ≤ n ∧ 2*(3*C+2+1) ≤ n ∧ 1/(n:ℝ) ≤ δ/2 ∧
      ∀ j, Good δ n j → BaseSupply n C L (point n j) := by
  obtain ⟨C,_,h⟩ := LiveChart.build (LiveChart.Front.routed LiveChart.Front.crossing)
    (by linarith : 0 < δ/2) (by linarith) L hl
  obtain ⟨N,base⟩ := h.base
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  refine ⟨C,max N k,?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂,req⟩ := base n (by omega)
  refine ⟨hn₁,hn₂,?_,fun j h => req _ h.1 h.2⟩
  have hk' := (div_lt_iff₀ hd).mp (hk.trans_le (Nat.cast_le.mpr (show k ≤ n by omega)))
  have : 0 < n := by omega
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith

end Grid
end ThinMatmul.BudgetTransfer
