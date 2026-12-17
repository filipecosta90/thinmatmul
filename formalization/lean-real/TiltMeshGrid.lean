import TiltMesh
import SeedPaid

/-! Active integer grid for arbitrary aspect ratios. Integer requests
choose their entry by one division, including at either endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5100
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale
variable {n q M L t u v : ℕ} {A B ρ σ : ℝ} {j : Fin (n+1)} {F : Formula}

namespace Flat.Mesh

theorem close_of_gap (ht : 0 < t) (hn : 0 < n) (gap : 1/(n:ℝ) ≤ 1/(t:ℝ)/2)
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) :
    ∃ j : Aspect n t, |Grid.point n j.val-ρ| ≤ 1/n := by
  have pos : 0 < (n:ℝ) := by positivity
  have top : ρ*(n:ℝ) ≤ n := mul_le_of_le_one_left pos.le (by linarith [show 0 ≤ 1/(t:ℝ) by positivity])
  let j : Fin (n+1) := ⟨⌊ρ*(n:ℝ)⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le top)⟩
  have left : Grid.point n j ≤ ρ :=
    (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg ((by positivity : 0 ≤ 1/(t:ℝ)).trans lo) pos.le))
  have right : ρ < Grid.point n j + 1/n := by
    rw [Grid.point,← add_div]
    exact (lt_div_iff₀ pos).mpr (Nat.lt_floor_add_one _)
  have on := (active_iff ht hn j).mpr ⟨by linarith,by linarith⟩
  exact ⟨⟨j,on⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem close (paid : Paid n t L) (ht : 2 ≤ t)
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) :
    ∃ j : Aspect n t, |Grid.point n j.val-ρ| ≤ 1/n :=
  close_of_gap (by omega) (Nat.lt_of_lt_of_le (by decide) paid.large) paid.gap lo hi

def choose (n t u v : ℕ) : Option (Aspect n t) :=
  let j := Grid.pick n u v
  if on : active t j then some ⟨j,on⟩ else none

theorem choose_integer (ht : 0 < t) (hn : 0 < n) (gap : 1/(n:ℝ) ≤ 1/(t:ℝ)/2)
    (hv : 0 < v) (lo : v ≤ t*u) (hi : t*u+v ≤ t*v) :
    ∃ j : Aspect n t, choose n t u v = some j ∧ j ∈ aspectList n t ∧
      |Grid.point n j.val - (u:ℝ)/v| ≤ 1/n := by
  have left : 1/(t:ℝ) ≤ (u:ℝ)/v := by
    field_simp
    nlinarith [show (v:ℝ) ≤ t*u by exact_mod_cast lo]
  have right : (u:ℝ)/v ≤ 1-1/(t:ℝ) := by
    field_simp
    nlinarith [show (t:ℝ)*u+v ≤ t*v by exact_mod_cast hi]
  obtain ⟨good,near⟩ := Grid.pick_good (by positivity) hn gap hv left right
  have on := (active_iff ht hn _).mpr good
  exact ⟨⟨_,on⟩,dite_eq_left on,aspect_hit _ on,near⟩

end Flat.Mesh

end ThinMatmul.BudgetTransfer
