import SectionThreePower
import SectionThreeScores

/-! A backward path through one triangular map changes at most three
times the width of the band. Encode a path endpoint by its changed
positions and the new digits in those positions. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset
noncomputable section
variable {d m : ℕ}

def dist (w y : Word d m) := (univ.filter fun i => w i ≠ y i).card

def options (w : Word d m) (k : ℕ) := univ.filter fun y => dist w y ≤ k

theorem option_count (hm : 0 < m) (w : Word d m) (k : ℕ) :
    (options w k).card ≤ 2^d * m^k := by
  let subsets := (univ : Finset (Finset (Fin d))).filter fun s => s.card ≤ k
  let fill := fun (s : Finset (Fin d)) (t : ↥s → Fin m) (j : Fin d) =>
    if hj : j ∈ s then t ⟨j,hj⟩ else w j
  let words := fun s => univ.image (fill s)
  have sub : options w k ⊆ subsets.biUnion words := by
    intro y hy
    let s := univ.filter fun i => w i ≠ y i
    apply mem_biUnion.mpr
    refine ⟨s,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,?_⟩
    apply mem_image.mpr
    refine ⟨fun j => y j,mem_univ _,?_⟩
    funext j
    simp only [fill]
    split
    · rfl
    · next h => simpa [s] using h
  have size : subsets.card ≤ 2^d := by
    exact (card_le_univ _).trans_eq (by simp)
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _s ∈ subsets, m^k := by
      apply sum_le_sum
      intro s hs
      have h := (mem_filter.mp hs).2
      apply (card_image_le (s := univ) (f := fill s)).trans
      simp only [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
      exact Nat.pow_le_pow_right hm h
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ size

theorem dist_triangle (w v y : Word d m) : dist w y ≤ dist w v + dist v y := by
  unfold dist
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  simp only [mem_union, mem_filter, mem_univ, true_and] at *
  exact or_iff_not_imp_left.mpr fun h => (not_not.mp h) ▸ hj

def Ordered (σ : ℝ) (w v : Word d m) :=
  ∀ i, w i ≠ v i → 1 ≤ σ * (centered (v i) - centered (w i))

theorem Ordered.trans {σ : ℝ} {w v y : Word d m} (h : Ordered σ w v)
    (g : Ordered σ v y) : Ordered σ w y := by
  intro i ne
  by_cases x : w i = v i
  · rw [x]; exact g i (x ▸ ne)
  by_cases z : v i = y i
  · rw [← z]; exact h i x
  linarith only [h i x,g i z]

theorem rise {σ : ℝ} {w y : Word d m} (h : Ordered σ w y) :
    (dist w y:ℝ) ≤ σ*(grade y - grade w) := by
  unfold dist grade
  rw [card_filter, Nat.cast_sum, ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : w i = y i
  · simp [e]
  · simpa [e] using h i e

def far (k : ℕ) (w : Word d m) := (k:ℝ) ≤ |grade w|

theorem within {σ : ℝ} {w v y : Word d m} {k : ℕ} (hs : |σ| = 1)
    (h : Ordered σ w v) (h₀ : ¬ far k w) (h₁ : ¬ far k v) (short : dist v y ≤ k) :
    dist w y ≤ 3*k := by
  have he := rise h
  have bound : (dist w v:ℝ) ≤ (2:ℝ)*k := by
    have g := (abs_sub (grade v) (grade w))
    have t := le_abs_self (σ*(grade v - grade w))
    rw [abs_mul,hs,one_mul] at t
    unfold far at *
    linarith only [he,g,t,lt_of_not_ge h₀,lt_of_not_ge h₁]
  have p : dist w v ≤ 2*k := by exact_mod_cast bound
  exact (dist_triangle w v y).trans (by omega)

end
end ThinMatmul.SectionThree
