import IntegerScale

/-! Fix an integral additive term for all three denominator floors.
Shrinking the geometric margin allows rounding this term upward. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real Cascade BudgetTransfer ShortListScale Filter
noncomputable section
variable {δ A : ℝ} {L B : ℕ}

theorem geometry (hd : 0 < δ) (hl : 184921 ≤ L) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    ∃ (D : ℝ) (D₀ : ℕ), 1 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ρ x : ℝ,
      δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
      let q := SharpBoundary.quotient L D₀ n x
      Φ n ≤ q ∧ x/(2*n)≤q ∧ (q:ℝ)≤x/n ∧
      ∀ (M : ℕ) (F : Formula), IntegralFamily n q M L ρ A F →
        ∃ y : ℝ, ∃ u v : ℕ, Fill F n q M B D ρ x y u v := by
  let D₀ := ⌈(A+B+4)/(2*δ)+A⌉₊
  let R := (D₀:ℝ)-A
  have margin : (A+B+4)/(2*δ) ≤ R := by
    unfold R D₀
    exact le_sub_iff_add_le.mpr (Nat.le_ceil _)
  have ap : 0 < A := by linarith
  have rp : 0 < R := lt_of_lt_of_le (by positivity) margin
  let δ' := (A+B+4)/(2*R)
  have dn : 0 < δ' := by unfold δ'; positivity
  have base : A+B+4 = 2*δ'*R := by unfold δ'; field_simp
  have le : δ' ≤ δ := by
    rw [show δ' = (A+B+4)/(2*R) by rfl,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*δ)).mp margin]
  let D := (L:ℝ)+R+3*A+2
  let C := 4*((L:ℝ)+R+A)
  have large : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have c : 1 ≤ C := by unfold C; linarith
  obtain ⟨N,good⟩ := eventually_atTop.1 (eventually_scale c)
  refine ⟨D,D₀,by unfold D; linarith,max N 513,?_⟩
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
  let q := SharpBoundary.quotient L D₀ n x
  have p : (n:ℝ) ≤ G := by unfold G; linarith
  have r : G ≤ 5*(n:ℝ)/4 := by unfold G; linarith only [h,bound]
  obtain ⟨a,b,c,first,last⟩ := floor_bounds np p r hx q (by unfold q G R; rw [sub_add_cancel]; rfl)
  have sig := (BlockVariance.parameters np).1
  have u : 1 ≤ q := le_trans (by
    unfold Φ; exact Nat.mul_pos (by omega) (by omega)) a
  refine ⟨a,b,c,?_⟩
  intro M F f
  exact geometry_at dn (le.trans lo) (by linarith) large ha hb u s rp.le base (by unfold D; linarith)
    (by unfold D; linarith) first last F f

end
end ThinMatmul.IntegerScale
