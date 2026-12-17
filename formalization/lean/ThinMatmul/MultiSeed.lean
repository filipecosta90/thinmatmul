import ThinMatmul.MultiRank
import ThinMatmul.PopulationSizes
import ThinMatmul.MultiConstruction

/-! The rank part of the earlier finite formula lemma, with no circuit, history, width
or field-size hypotheses. The logarithm is specified by the quotient
identity and the upper tangent bound. -/
namespace ThinMatmul.MultiState
open Lean.Grind Std ThinMatmul.Gains ThinMatmul.FiniteCuts
open ThinMatmul.Population (mesh_size r ell side width terms)
open ThinMatmul.Construction (loss)
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {n g h a : Nat}

theorem degree_bound (hn : 257 ≤ n) (hg : 1000 ≤ g) (ha : a ≤ 2*(n+20*ell n+1)) :
    a ≤ 2^(g*n^2*r n) := by
  have hs := Population.ell_small hn
  have hr := (mesh_size hn).1
  have power : n+3 ≤ g*n^2*r n := by
    have t : n ≤ n^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    have u := Nat.mul_le_mul (show 2 ≤ g by omega) t
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hr)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) power)
  have := Nat.lt_two_pow_self (n := n)
  rw [Nat.pow_add]
  omega

theorem degree_loss (hn : 257 ≤ n) (hg : 1000 ≤ g) :
    g*n^2*r n ≤ loss g (r n) n := by
  have ht : g ≤ constant g := by
    have u := Nat.le_mul_of_pos_right (2*g+2) (show 0 < 2*g+1 by omega)
    unfold constant; omega
  rw [loss,Nat.mul_right_comm g]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) (Nat.pow_le_pow_right (by omega) (by decide))

/-- A uniform side length and width work over all fields. The count of
distinct first forms is left unconstrained here. -/
theorem rank_seed (L : Log A) (hn : 257 ≤ n) (hg : 1000 ≤ g) (ph : 2 < h)
    (big : 4*(8*h*constant g)^2 ≤ n) :
    ∃ b k, 2 ≤ b ∧ b ≤ 2^(n^9+loss g (r n) n) ∧ k ≤ b ∧ b^(h-2) ≤ k^(2*h) ∧
      ∀ (K : Type u) [Field K], ∃ R e, R^h ≤ (b*b)^h*b ∧
        ∃ F : FiniteFormula.Raw K b k R e, F.Correct := by
  have sz := Population.sizes L hn hg (a := 1) (Nat.pow_pos (by decide))
  obtain ⟨H,hp,fit,top⟩ := SeedSizes.root sz.copies
  obtain ⟨lo,hi⟩ := SeedSizes.dimensions sz.low sz.high hp fit top
  obtain ⟨hr,_,mesh⟩ := mesh_size hn
  obtain ⟨pl,room,_⟩ := SeedSizes.scale ph (by unfold constant; omega : 0 < constant g) hr mesh big
  have c := SeedSizes.cheap ph pl room lo
  have two : 2 ≤ H*side n := by
    have tmp : 1 ≤ (4*loss g (r n) n+2)*h := Nat.mul_pos (by omega) (by omega)
    rw [← Nat.pow_mul] at c
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) tmp) c
  refine ⟨H*side n,width n,two,hi,Nat.le_trans sz.crop (Nat.le_mul_of_pos_left _ hp),
    SeedSizes.wide ph pl room hi sz.width,?_⟩
  intro K _
  obtain ⟨a,_,ha,F,hF⟩ := single_product K n H hp sz.size fit
  have degree := Nat.le_trans (degree_bound hn hg ha)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (degree_loss hn hg))
  have bound := SeedSizes.costs (Copies.Formula.loss hp top _) sz.products degree c
  have extra : terms n ≤ terms n*2^loss g (r n) n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact ⟨_,_,Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ extra) _) bound,F,hF⟩

end ThinMatmul.MultiState
