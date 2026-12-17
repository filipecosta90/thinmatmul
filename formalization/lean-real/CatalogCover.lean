import CatalogTable

/-! For fixed n a list of at most n+1 catalogues covers every real
aspect in the prescribed interval. All subsequent calls use the
same list. No comparison of real numbers is required to try it. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer Grid
variable {δ ρ : ℝ} {n C L : ℕ}

structure Station (n C L : ℕ) where
  label : ℝ
  cat : Catalog n C L label

structure Strip (δ : ℝ) (n C L : ℕ) where
  stations : List (Station n C L)
  short : stations.length ≤ n+1
  near : ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ → ∃ u ∈ stations, |u.label-ρ| ≤ 1/n

theorem strip (p : Table δ n C L) : Nonempty (Strip δ n C L) := by
  classical
  let pack (j : Fin (n+1)) : Option (Station n C L) :=
    if h : Good δ n j then some ⟨point n j,p.atPoint j h⟩ else none
  refine ⟨(List.finRange (n+1)).filterMap pack,?_,?_⟩
  · exact (List.length_filterMap_le _ _).trans List.length_finRange.le
  intro ρ lo hi
  have hd := p.pos
  have hn : 0 < n := by have := p.large;omega
  have np : 0 < (n:ℝ) := by positivity
  have lp := hd.le.trans lo
  have ub : ρ*(n:ℝ) ≤ n := mul_le_of_le_one_left np.le (by linarith)
  let j : Fin (n+1) := ⟨⌊ρ*(n:ℝ)⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le ub)⟩
  have b : point n j ≤ ρ := (div_le_iff₀ np).mpr (Nat.floor_le (by positivity))
  have e : ρ < point n j + 1/n := by
    rw [point,← add_div]
    exact (lt_div_iff₀ np).mpr (Nat.lt_floor_add_one _)
  have fine := p.fine
  have good : Good δ n j := ⟨by linarith,by linarith⟩
  refine ⟨⟨_,p.atPoint j good⟩,List.mem_filterMap.mpr ⟨j,List.mem_finRange j,?_⟩,?_⟩
  · exact dite_eq_left good
  · change |point n j-ρ| ≤ 1/n
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end ThinMatmul.Cascade.Compile
