import ThinMatmul.Copies
import ThinMatmul.BlockVarianceBudget

/-!
# From the square case of the short list to the earlier finite formula lemma

The paper takes q=n^5 and hence tensor power one. The hypotheses
below are finite integer versions of the three required margins.
The number of independent copies need not be a square.
-/
namespace ThinMatmul.Copies
open Lean.Grind FiniteFormula
universe u
variable {I C k r e a : Nat} {K : Type u} [CommRing K]

structure Margins (I C k r e a : Nat) where
  sideBits : Nat
  outerBits : Nat
  widthLoss : Nat
  termLoss : Nat
  saving : Nat
  positive : 0 < I
  side : 2 ≤ C
  lower : 2^sideBits ≤ C
  copies : Nat.sqrt I ≤ 2^outerBits
  upper : k ≤ C
  width : C ≤ k^2 * 2^widthLoss
  terms : r ≤ I*(C*C)*2^termLoss
  extra : 2^saving*e ≤ I*(C*C)
  enoughWidth : (outerBits+widthLoss)*a ≤ 2*sideBits
  enoughTerms : (2+termLoss)*a ≤ sideBits
  enoughSaving : 2+4*a ≤ saving

namespace Margins
variable (m : Margins I C k r e a)
include m

theorem positive_root : 0 < Nat.sqrt I := by
  have h := Nat.lt_succ_sqrt I
  have := m.positive
  by_cases eq : Nat.sqrt I = 0
  · rw [eq] at h; omega
  · omega

theorem cover : C ≤ Nat.sqrt I*C := Nat.le_mul_of_pos_left _ m.positive_root

theorem volume : I*(C*C) ≤ 4*((Nat.sqrt I*C)*(Nat.sqrt I*C)) := by
  rw [← Nat.mul_assoc 4]
  exact Formula.loss m.positive_root (Nat.lt_succ_sqrt I) C

theorem scaled_width (ha : 2 ≤ a) :
    (Nat.sqrt I*C)^(a-2) ≤ k^(2*a) := by
  let b := Nat.sqrt I*C
  have h : b ≤ k^2 * 2^(m.outerBits+m.widthLoss) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul m.copies m.width) (Nat.le_of_eq (by ac_rfl))
  have p : (2^(m.outerBits+m.widthLoss))^a ≤ b^2 := by
    rw [← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) m.enoughWidth) ?_
    rw [Nat.mul_comm 2,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans m.lower m.cover) _
  have pos : 0 < b := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) m.side) m.cover
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) pos)
  rw [← Nat.pow_add,Nat.sub_add_cancel ha,Nat.pow_mul k]
  exact Nat.le_trans (Nat.pow_le_pow_left h _) (by
    rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ p)

theorem scaled_terms :
    r^a ≤ ((Nat.sqrt I*C)*(Nat.sqrt I*C))^a*(Nat.sqrt I*C) := by
  have h := Nat.le_trans m.terms (Nat.mul_le_mul_right (2^m.termLoss) m.volume)
  rw [Nat.mul_comm 4, Nat.mul_assoc] at h
  have small : (4*2^m.termLoss)^a ≤ Nat.sqrt I*C := by
    change (2^2*2^m.termLoss)^a ≤ _
    rw [← Nat.pow_add,← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) m.enoughTerms)
      (Nat.le_trans m.lower m.cover)
  exact Nat.le_trans (Nat.pow_le_pow_left h a) (by
    rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ small)

theorem scaled_extra : 16^a*e ≤ (Nat.sqrt I*C)*(Nat.sqrt I*C) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← Nat.mul_assoc,show 4*16^a = 2^(2+4*a) by rw [Nat.pow_add,Nat.pow_mul]]
  exact Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) m.enoughSaving)) (Nat.le_trans m.extra m.volume)

theorem finite (ha : 2 ≤ a) (F : Formula K I C k r e) (ok : F.Correct) :
    ExistsFormula K (Nat.sqrt I*C) a :=
  F.exists_formula m.positive_root (Nat.lt_of_lt_of_le (by decide) m.side) (Nat.sqrt_le I) ok
    (Nat.le_trans m.side m.cover) (Nat.le_refl _) (Nat.le_trans m.upper m.cover)
    (m.scaled_width ha) m.scaled_terms m.scaled_extra

end Margins
end ThinMatmul.Copies
