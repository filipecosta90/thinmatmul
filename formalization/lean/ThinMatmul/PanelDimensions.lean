import Std

/-! Finite size comparisons for the two digit lengths in Appendix A. -/

namespace ThinMatmul.Panel

theorem dimension_facts {p t d Q s n : Nat} (hp : p = 2^32) (ht : 16 ≤ t)
    (hd : d = 512*t) (hq : Q = p^t) (hs : s = p^(d/2)) (hn : n ≤ 2^t) :
    t ≤ s*s ∧ d ≤ Q ∧ Q ≤ 8^d ∧ n ≤ s ∧ n * (2^t * (p^t + 1)) ≤ s := by
  subst p Q s
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  have small : t ≤ 2^t := Nat.le_of_lt Nat.lt_two_pow_self
  have large : 2^t ≤ 2^(32*(d/2)) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_, Nat.le_trans hn large, ?_⟩
  · exact Nat.le_trans (Nat.le_trans small large) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  · calc
      d = 2^9 * t := by omega
      _ ≤ 2^9 * 2^t := Nat.mul_le_mul_left _ small
      _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 8 = 2^3 by decide, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have h : 2^(32*t) + 1 ≤ 2^(32*t+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    apply Nat.le_trans (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ h))
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end ThinMatmul.Panel
