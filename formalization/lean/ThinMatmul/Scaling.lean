import ThinMatmul.Reduction

/-!
Integer parameters for Section 3. Write θ=1/t, β=z/(2(z+2)).
One scale step adds 2t(z+1) digits to the tensor power, leaving at least
2t digits for the block side. An expansion costs at most b^i extra
requests per entry, while the error denominator is only 2^i.
They must be kept separate because the seed side b may be very large.
-/
namespace ThinMatmul.Scaling
open ThinMatmul.ScanCost
variable {b k t z i N B r : Nat}

def step (t z : Nat) := 2*t*(z+2)
def depth (t z i : Nat) := 2*t*(z+1)*i
def denominator (t z : Nat) := 4*step t z
def start (t z : Nat) := 4 + step t z + (z+2)*z
def threshold (B t z : Nat) := (B^step t z)^start t z
def saving (B t z : Nat) := 2*B*step t z

theorem find_scale {x : Nat} (hx : 1 < x) (hn : 0 < N) :
    ∃ i, x^i ≤ N ∧ N < x^(i+1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨0, by simp, by simpa [h]⟩
    obtain ⟨i,hi,hj⟩ := ih (by omega)
    by_cases hm : n+1 < x^(i+1)
    · exact ⟨i,by omega,hm⟩
    have h' := Nat.pow_lt_pow_right hx (show i+1 < i+1+1 by omega)
    exact ⟨i+1,by omega,by omega⟩

theorem quadratic_le (hi : 4 ≤ i) : i*i ≤ 2^i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i = 3
    · subst i; decide
    have := ih (by omega)
    have sq := Nat.mul_le_mul_left i (show 3 ≤ i by omega)
    rw [Nat.pow_succ]
    grind

theorem step_pos (ht : 0 < t) : 0 < step t z := by
  unfold step
  exact Nat.mul_pos (by omega) (by omega)

theorem scale_choice (hb : 2 ≤ b) (bound : b ≤ B) (ht : 0 < t)
    (hn : threshold B t z ≤ N) :
    ∃ i, start t z ≤ i ∧ b^(step t z*i) ≤ N ∧ N < b^(step t z*(i+1)) := by
  have hs : 1 < b^step t z :=
    Nat.lt_of_lt_of_le hb (by simpa using (Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ step t z from step_pos ht)))
  have h : (b^step t z)^start t z ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left bound _) _) hn
  obtain ⟨i,hi,hi'⟩ := find_scale hs
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) h)
  exact ⟨i,by
    apply Nat.le_of_not_gt
    intro lt
    have contra := Nat.pow_le_pow_right (show 0 < b^step t z by omega)
      (show i+1 ≤ start t z by omega)
    omega,by rwa [Nat.pow_mul],by rwa [Nat.pow_mul]⟩

theorem depth_bounds (ht : 0 < t) (hi : start t z ≤ i) :
    0 < depth t z i ∧ depth t z i ≤ 2^i ∧ 2^i ≤ 8^depth t z i := by
  unfold start step at hi
  have small : 2*t*(z+1) ≤ i := by
    have := Nat.mul_le_mul_left (2*t) (show z+1 ≤ z+2 by omega)
    omega
  have pos : 0 < 2*t*(z+1) := Nat.mul_pos (by omega) (by omega)
  have le := Nat.le_mul_of_pos_left i pos
  exact ⟨Nat.mul_pos pos (by omega), Nat.le_trans (Nat.mul_le_mul_right _ small)
    (quadratic_le (by omega)), Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 8) _)
      (Nat.pow_le_pow_right (by decide) le)⟩

theorem width (hb : 2 ≤ b) (hi : start t z ≤ i)
    (top : N < b^(step t z*(i+1))) (wide : b^(z+1) ≤ k^(2*(z+2)))
    {m : Nat} (want : m^(2*(z+2)) ≤ N^z) : m ≤ k^depth t z i := by
  have he : step t z * (i+1) * z ≤ (z+1)*depth t z i := by
    have h : (z+2)*z ≤ i := by unfold start at hi; omega
    have := Nat.mul_le_mul_left (2*t) h
    unfold step depth
    grind
  apply (Nat.pow_le_pow_iff_left (by omega : 2*(z+2) ≠ 0)).mp
  calc
    _ ≤ N^z := want
    _ ≤ (b^(step t z*(i+1)))^z := Nat.pow_le_pow_left (Nat.le_of_lt top) _
    _ ≤ (b^(z+1))^depth t z i := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) he
    _ ≤ _ := by
      rw [← Nat.pow_mul k, Nat.mul_comm (depth t z i), Nat.pow_mul]
      exact Nat.pow_le_pow_left wide _

theorem saving_power (hb : b ≤ B) (hi : 0 < i)
    (top : N < b^(step t z*(i+1))) : N ≤ (2^i)^saving B t z := by
  calc
    N ≤ b^(step t z*(i+1)) := Nat.le_of_lt top
    _ ≤ (2^B)^(step t z*(i+1)) :=
      Nat.pow_le_pow_left (Nat.le_trans hb (Nat.le_of_lt (Nat.lt_two_pow_self))) _
    _ ≤ _ := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.mul_le_mul_left (B*step t z) (show i+1 ≤ 2*i by omega)
      unfold saving
      grind

theorem block_side (hb : 2 ≤ b) (low : b^(step t z*i) ≤ N) :
    (b^i * b^i)^t ≤ cutoff N (b^depth t z i) := by
  have hp : 0 < b^depth t z i := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hp
  apply Nat.le_trans _ (Nat.le_trans low ((cutoff_le_iff hp).mp (Nat.le_refl _)))
  rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
  unfold depth step
  have : (i+i)*t + 2*t*(z+1)*i = 2*t*(z+2)*i := by grind
  rw [this]; exact Nat.le_refl _

end ThinMatmul.Scaling
