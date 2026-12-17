import ThinMatmul.PackedRamProgram

/-!
# Integer bounds for grouping, tables and fixed powers

The width hypothesis s ≤ C*w is the bounded field-size assumption
in units of the table cut width. The constants below also cover
coefficients wider than one cut.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind Universal
universe u v z
variable {U : Type u} {V : Type v} {W : Type z}
  [IntModule U] [IntModule V] [IntModule W]
variable {M P w g s t C T : Nat}

def lanes (w s : Nat) := max 1 (w/s)

theorem lanes_pos (w s : Nat) : 0 < lanes w s := Nat.le_max_left _ _

theorem blocks_min {n b : Nat} (hw : 0 < w) (h : n ≤ b*w) : blocks n w ≤ b := by
  apply Nat.le_of_lt_succ
  rw [blocks,Nat.div_lt_iff_lt_mul hw,Nat.succ_mul]
  omega

theorem lane_bits (hs : 0 < s) (small : s ≤ C*w) :
    w ≤ 2*lanes w s*s ∧ lanes w s*s ≤ C*w := by
  have pos := lanes_pos w s
  have lo : w/s ≤ lanes w s := Nat.le_max_right _ _
  have hi := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (w/s))
  have z := Nat.mul_le_mul_right s (show w/s+1 ≤ 2*lanes w s by omega)
  refine ⟨Nat.le_trans (Nat.le_of_lt hi) z,?_⟩
  by_cases h : w/s ≤ 1
  · rw [lanes,Nat.max_eq_left h,Nat.one_mul]; exact small
  · have c : 0 < C := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le hs small)
    rw [lanes,Nat.max_eq_right (by omega : 1 ≤ w/s)]
    exact Nat.le_trans (Nat.div_mul_le_self w s) (Nat.le_mul_of_pos_left _ c)

theorem replication (h : 1 < lanes w s) : 2^s ≤ (2:Nat)^w := by
  have a : 1 < w/s := by unfold lanes at h; omega
  have hs : s ≤ w := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < w/s))
    (Nat.div_mul_le_self w s)
  exact Nat.pow_le_pow_right (by decide) hs

theorem group_bounds (P : Nat) (hw : 0 < w) (hs : 0 < s) (small : s ≤ C*w) :
    let b := blocks P (lanes w s)
    blocks (P*s) w ≤ b*C ∧ b ≤ 2*blocks (P*s) w := by
  obtain ⟨lo,hi⟩ := lane_bits hs small
  have pos := lanes_pos w s
  have h₁ := (blocks_bounds P pos).1
  have h₂ := (blocks_bounds (P*s) hw).1
  constructor
  · apply blocks_min hw
    apply Nat.le_trans (Nat.mul_le_mul_right s h₁)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hi
  · apply blocks_min pos
    apply Nat.le_of_mul_le_mul_right _ hs
    apply Nat.le_trans h₂
    refine Nat.le_trans (Nat.mul_le_mul_left _ lo) ?_
    exact Nat.le_of_eq (by ac_rfl)

theorem total_groups (M : Nat) (hw : 0 < w) (hs : 0 < s) (small : s ≤ C*w)
    (long : w ≤ P*s) :
    M * blocks P (lanes w s) ≤ 4 * blocks (M*P*s) w := by
  apply Nat.le_of_mul_le_mul_right _ hw
  obtain ⟨_,hi⟩ := group_bounds P hw hs small
  have t : blocks (P*s) w * w ≤ 2*(P*s) := by
    have := (blocks_bounds (P*s) hw).2
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hi))
  rw [Nat.mul_assoc M,Nat.mul_assoc 2,Nat.mul_assoc 4]
  apply Nat.le_trans (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 t))
  apply Nat.le_trans _ (Nat.mul_le_mul_left 4 (blocks_bounds (M*P*s) hw).1)
  exact Nat.le_of_eq (by rw [show 4 = 2*2 by decide]; ac_rfl)

/-- With a single lane count, either input can use its own bit width. -/
theorem table_bound (μ : Biadditive U V W) (E : Encoding U s) (F : Encoding V t)
    (hw : 0 < w) (smallU : g*s ≤ C*w) (smallV : g*t ≤ C*w) :
    (positions g s t w).size ≤ C*C ∧
    (table μ E F g w).length ≤ C*C*2^(2*w) := by
  have h := Nat.mul_le_mul (blocks_min hw smallU) (blocks_min hw smallV)
  rw [lookups,table_length]
  exact ⟨h,Nat.mul_le_mul_right _ h⟩

theorem table_power (budget : 2^(16*w) ≤ M*P) : (2^(2*w))^8 ≤ M*P := by
  rw [← Nat.pow_mul,show 2*w*8 = 16*w by omega]
  exact budget

def RoundedRoot (M T A : Nat) := M ≤ A^T ∧ (A-1)^T < M

theorem root_bound {A : Nat} (h : RoundedRoot M T A) : A^T ≤ 2^T*M := by
  obtain ⟨lo,hi⟩ := h
  by_cases he : A ≤ 1
  · exact Nat.le_trans (Nat.pow_le_pow_left (by omega : A ≤ 2) T)
      (Nat.le_mul_of_pos_right _ (by omega))
  · have h₁ : A ≤ 2*(A-1) := by omega
    apply Nat.le_trans (Nat.pow_le_pow_left h₁ T)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hi)

/-- A size bound for the actual integral root dimensions. -/
theorem tensor_bound {A B D : Nat} (ha : RoundedRoot M T A) (hb : RoundedRoot P T B)
    (h : D ≤ C*(A*B)) : T * D^T ≤ T * ((4*C)^T * (M*P)) := by
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left h T)
  rw [Nat.mul_pow,Nat.mul_pow A]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (root_bound ha) (root_bound hb)))
  rw [show 4 = 2*2 by decide,Nat.mul_pow _ C,Nat.mul_pow 2]
  exact Nat.le_of_eq (by ac_rfl)

end ThinMatmul.PackedRam
