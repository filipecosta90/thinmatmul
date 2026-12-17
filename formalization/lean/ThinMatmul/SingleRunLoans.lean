import ThinMatmul.SingleRun

/-!
# Paying each of the three loans

The balances are in bits on a single pair. D is an inverse gain rate,
L the loan per root and E d the allowed loss in a run or on a prefix.
-/

namespace ThinMatmul.SingleRun
variable {n d S t x y z D L E : Nat}

theorem next_of_cubes (h : y^3 ≤ (t*x)^3*n) (small : (t*S)^3 ≤ n^2) :
    y*S ≤ x*n := by
  apply cube_le
  rw [Nat.mul_pow,Nat.mul_pow]
  calc
    _ ≤ (t*x)^3*n*S^3 := Nat.mul_le_mul_right _ h
    _ = x^3*n*(t*S)^3 := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ x^3*n*n^2 := Nat.mul_le_mul_left _ small
    _ = x^3*n^3 := by rw [show n^3 = n^2*n from Nat.pow_succ _ 2]; ac_rfl

theorem loans (hn : 8 ≤ n) (hd : n ≤ d) (small : (4*S)^3 ≤ n^2) :
    first n d*S ≤ d ∧ second n d*S ≤ first n d*n ∧ last n d*S ≤ second n d*n := by
  have pos : 0 < n := by omega
  have fst : first n d ≤ d ∧ (first n d)^3*n^2 ≤ d^3 ∧ d^3 < (first n d+1)^3*n^2 :=
    ratio_spec d (Nat.pow_pos pos)
  have snd : second n d ≤ d ∧ (second n d)^3*n ≤ d^3 ∧ d^3 < (second n d+1)^3*n :=
    ratio_spec d pos
  obtain ⟨p,q,r,s,eq⟩ := partition hn hd
  refine ⟨?_,next_of_cubes (t := 2) ?_
    (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) small),next_of_cubes ?_ small⟩
  · apply cube_le
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) small)) fst.2.1
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc,← Nat.pow_two]
    exact Nat.le_trans snd.2.1 (Nat.le_trans (Nat.le_of_lt fst.2.2)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
  · calc
      _ ≤ (2*d)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 2^3*d^3 := Nat.mul_pow _ _ _
      _ ≤ 2^3*((2*second n d)^3*n) := Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.le_of_lt snd.2.2) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
      _ = (4*second n d)^3*n := by
        rw [← Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_assoc]

theorem gain_step {a b : Nat} (hD : 0 < D)
    (gain : D*x + n*a ≤ D*(y+E*d)) (paid : b*(D*L) ≤ a*n) :
    x+L*b ≤ y+E*d := by
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (D*L)]
  exact Nat.le_trans (Nat.add_le_add_left (by rw [Nat.mul_comm n]; exact paid) _) gain

theorem coverage (hn : 8 ≤ n) (hd : n ≤ d) (hD : 0 < D)
    (small : (4*(D*L))^3 ≤ n^2) (initial : (3*E+1)*d ≤ x)
    (gain₁ : D*x + n*first n d ≤ D*(y+E*d))
    (gain₂ : D*y + n*second n d ≤ D*(z+E*d)) :
    L*first n d + E*d ≤ x ∧ L*second n d + E*d ≤ y ∧ L*last n d + E*d ≤ z := by
  obtain ⟨init,mid,fin⟩ := loans hn hd small
  have bound : L*first n d ≤ d := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hD)) init
  have g := gain_step hD gain₁ mid
  have h := gain_step hD gain₂ fin
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at initial
  omega

end ThinMatmul.SingleRun
