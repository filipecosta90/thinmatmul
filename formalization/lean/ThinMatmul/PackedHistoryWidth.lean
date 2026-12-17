import ThinMatmul.PackedHistoryDigits

/-!
Integer forms of the bit bounds for ranks in Appendix E. The cost of
excluding both endpoints is at most a factor 1+512 j/B in capacity.
Rounding up the number of digits loses at most one more base-B digit.
-/
namespace ThinMatmul.PackedHistory
variable {B j : Nat}

theorem omitted (hb : 4 ≤ B) (j : Nat) :
    B * B^j ≤ B * (B-2)^j + 2*j * B^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have smaller := Nat.pow_le_pow_left (show B-2 ≤ B by omega) j
    calc
      _ = B * B^j * B := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (B * (B-2)^j + 2*j * B^j) * B := Nat.mul_le_mul_right B ih
      _ = B * (B-2)^(j+1) + 2*j * B^(j+1) + 2*B*(B-2)^j := by
        rw [Nat.add_mul, Nat.pow_succ, Nat.pow_succ, Nat.add_right_comm]
        congr 1
        · rw [Nat.mul_assoc B _ B, Nat.mul_comm 2 B, Nat.mul_assoc B 2, Nat.mul_comm 2, ← Nat.mul_add,
            ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        · rw [Nat.mul_assoc]
      _ ≤ B * (B-2)^(j+1) + 2*j * B^(j+1) + 2*B*B^j :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ smaller) _
      _ = _ := by rw [Nat.add_assoc, Nat.mul_add 2 j, Nat.add_mul, Nat.mul_one, Nat.pow_succ (n:=B) (m:=j)]
                  ac_rfl

theorem small_loss (hb : 4 ≤ B) (hj : 4*j ≤ B) : B^j ≤ 2*(B-2)^j := by
  have loss := omitted hb j
  have ok := Nat.mul_le_mul_right (B^j) hj
  rw [Nat.mul_assoc 4 j] at ok
  rw [Nat.mul_assoc 2 j] at loss
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
  rw [Nat.mul_left_comm B 2]
  omega

theorem constant_loss (hb : 4 ≤ B) (hj : j ≤ B) : B^j ≤ 256*(B-2)^j := by
  let k := B/4
  have h := Nat.pow_le_pow_left (small_loss hb (j := k) (by dsimp [k]; omega)) 8
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at h
  have fit : j ≤ k*8 := by dsimp [k]; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (B-2)^(k*8-j) from Nat.pow_pos (by omega))
  calc
    _ ≤ B^(k*8-j) * B^j :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = B^(k*8) := by rw [← Nat.pow_add, Nat.sub_add_cancel fit]
    _ ≤ 256*(B-2)^(k*8) := h
    _ = _ := by rw [Nat.mul_left_comm _ 256, ← Nat.pow_add, Nat.sub_add_cancel fit]

theorem endpoint_loss (hb : 4 ≤ B) (hj : j ≤ B) :
    B * B^j ≤ (B + 512*j) * (B-2)^j := by
  refine Nat.le_trans (omitted hb j)
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (constant_loss hb hj)) _) ?_)
  exact Nat.le_of_eq (by grind)

theorem capacity (hb : 4 ≤ B) (b : Batch) (hj : width B b ≤ B) :
    b.M ≤ B^width B b ∧ B^width B b ≤ 256*B*b.M := by
  obtain ⟨_,room,least⟩ := width_spec hb b
  refine ⟨Nat.le_trans room (Nat.pow_le_pow_left (by omega) _), ?_⟩
  cases e : width B b with
  | zero =>
    rw [Nat.pow_zero]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (bin_pos b.fit)
  | succ j =>
    have lt := least j (by omega)
    rw [e] at hj
    rw [Nat.pow_succ, Nat.mul_right_comm 256 B, Nat.mul_assoc 256 b.M B]
    exact Nat.le_trans (Nat.mul_le_mul_right B
      (Nat.le_trans (constant_loss hb (by omega)) (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))))
      (Nat.le_of_eq (Nat.mul_assoc ..))

theorem bit_capacity {w : Nat} (hb : 4 ≤ 2^w) (b : Batch) (hj : width (2^w) b ≤ 2^w) :
    b.M ≤ 2^(w * width (2^w) b) ∧ 2^(w * width (2^w) b) ≤ 2^(8+w)*b.M := by
  rw [Nat.pow_mul, Nat.pow_add]
  exact capacity hb b hj

end ThinMatmul.PackedHistory
