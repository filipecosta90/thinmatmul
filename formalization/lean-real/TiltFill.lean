import TiltFillAt
import TiltCascade

/-! Uniform geometry for filling the prescribed rectangle. The integer q
is fixed before choosing the list, independently of its tilt and of x
except through the single explicit floor. -/

set_option autoImplicit false

namespace ThinMatmul.Cascade
open Real ShortListScale BudgetTransfer Filter
noncomputable section

variable {δ A : ℝ} {L B : ℕ}

theorem geometry_fixed (hd : 0 < δ) (hl : 184921 ≤ L) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    ∃ D D₀ : ℝ, 1 ≤ D ∧ 0 ≤ D₀ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ρ x : ℝ,
      δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
      let q := SharpBoundary.quotient L D₀ n x
      Φ n ≤ q ∧ x/(2*n)≤q ∧ (q:ℝ)≤x/n ∧
      ∀ (M : ℕ) (F : Formula), IntegralFamily n q M L ρ A F →
        ∃ y : ℝ, ∃ u v : ℕ, Fill F n q M B D ρ x y u v := by
  let R := (A+B+4)/(2*δ)
  let D := (L:ℝ)+R+3*A+2
  let C := 4*((L:ℝ)+R+A)
  have large : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have ap : 0 < A := by linarith
  have rp : 0 ≤ R := by unfold R; positivity
  have base : A+B+4 = 2*δ*R := by unfold R; rw [mul_div_cancel₀ _ (by positivity)]
  have c : 1 ≤ C := by unfold C; linarith
  obtain ⟨N,good⟩ := eventually_atTop.1 (eventually_scale c)
  refine ⟨D,R+A,by unfold D; linarith,by positivity,max N 513,?_⟩
  intro n hn ρ x lo hi hx
  obtain ⟨enough,np⟩ := max_le_iff.mp hn
  have g := good n enough
  have s : A ≤ scale n := le_trans (by unfold C; linarith : A ≤ C) g.weight
  have sc := scale_one np
  have h := g.small_scale
  have bound := le_mul_of_one_le_right (show 0 ≤ R+A by positivity) sc
  have ll : 0 ≤ (L:ℝ)*scale n := mul_nonneg (by positivity) (by linarith)
  unfold C at h
  let G := (n:ℝ)+L*scale n+(R+A)
  let q := SharpBoundary.quotient L (R+A) n x
  have p : (n:ℝ) ≤ G := by unfold G; linarith
  have r : G ≤ 5*(n:ℝ)/4 := by unfold G; linarith only [h,bound]
  obtain ⟨a,b,c,first,last⟩ := floor_bounds np p r hx q rfl
  have sig := (BlockVariance.parameters np).1
  have u : 1 ≤ q := le_trans (by
    unfold Φ; exact Nat.mul_pos (by omega) (by omega)) a
  refine ⟨a,b,c,?_⟩
  intro M F f
  exact geometry_at hd lo hi large ha hb u s rp base (by unfold D; linarith)
    (by unfold D; linarith) first last F f

theorem geometry (hd : 0 < δ) (_hh : δ ≤ 1/2) (hl : 184921 ≤ L)
    (ha : 1 ≤ A) (hb : 1 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ →
    3*(n:ℝ)*Φ n ≤ x → ∀ M : ℕ, M^2≤n →
    ∃ q : ℕ, Φ n ≤ q ∧ x/(2*n)≤q ∧ (q:ℝ)≤x/n ∧
      ∀ F : Formula, IntegralFamily n q M L ρ A F →
        ∃ y : ℝ, ∃ u v : ℕ, Fill F n q M B D ρ x y u v := by
  obtain ⟨D,D₀,d,_,N,good⟩ := geometry_fixed hd hl ha hb
  refine ⟨D,d,N,?_⟩
  intro n hn ρ x lo hi hx M _
  obtain ⟨a,b,c,f⟩ := good n hn ρ x lo hi hx
  exact ⟨SharpBoundary.quotient L D₀ n x,a,b,c,f M⟩

end
end ThinMatmul.Cascade
