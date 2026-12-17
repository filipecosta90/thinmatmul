import SectionThreeNetwork
import OneGridWitness

/-! The polynomial short list supplies a square with a single tile.
Attach the two vector networks to the shared first-form network. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree
open FiniteFormula (Grid grid)
open OneGrid
noncomputable section
variable {K : Type} [Field K] {b k R H d g q : ℕ} {L η c W V : ℝ}

def Short.First (s : Short K b k R H d g q L η c W) (V : ℝ) :=
  ∀ t : ℕ, d ≤ t → ∃ J : Transpose.Network K (Grid t 1 × Grid (b^d) (b^d))
    (Grid t 1 × Expansion.Address b R d g q H),
    J.cost ≤ t * (b^d * b^d) * ⌈V⌉₊ ∧ ∀ x i z, J.eval x (i,z) =
      ScanCircuit.dot (grid _ _).entries s.formula.plan.first z (fun j => x (i,j))

theorem Short.available (s : Short K b k R H d g q L η c W) (first : s.First V) :
    Available K L η c (⌈V⌉₊:ℝ) := by
  classical
  have bp : 0 < b := Nat.pos_of_mul_pos_right s.positive
  have hB : 0 < b^d := by positivity
  have unit : count (b^d) (b^d) = 1 := by
    unfold count
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hB).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have tile : (tiles (b^d) (b^d) (b^d):ℝ) = 1 := by simp [tiles,unit]
  have area : ((b^d:ℕ):ℝ)^2 = ((b^2:ℕ):ℝ)^d := by
    rw [Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul,Nat.mul_comm d 2]
  have cover : b^d ≤ count (b^d) (b^d) * b^d := by rw [unit,one_mul]
  refine ⟨b^d,b^d,b^d,k^d,_,_,s.formula.plan,?_,s.formula.plan_ordinary,
    s.formula.plan_correct,hB,cover,cover,?_,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_pow]
    exact s.width
  · rw [tile,one_mul,add_comm,area]
    exact s.extra
  · rw [tile,one_mul,Expansion.plan_size,area]
    exact s.terms
  intro t ht
  obtain ⟨J,cost,ok⟩ := first t (Nat.cast_le.mp (s.batch.trans ht))
  obtain ⟨N,eq,ports⟩ := s.formula.networks s.fits s.positive J ok
  refine ⟨N,?_,?_⟩
  · rw [tile,one_mul,eq,sq ((b^d:ℕ):ℝ)]
    exact_mod_cast cost
  · rw [tile,one_mul,area]
    have bill := Nat.le_trans (Nat.le_add_right _ _) ports
    have fee := (Nat.cast_le (α:=ℝ) |>.mpr bill).trans s.ports
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul] at fee
    exact fee

end
end ThinMatmul.SectionThree
