import Std

/-!
# Pooling the dots of all roots on one pair

V is the incoming dot size. F is the product of reserved digit sizes,
G the product on return. The untouched quotient is ⌊V/F⌋. We represent
the ideal return by its numerator V·G with denominator F, and crop to
⌊(H−1)·V·G/(H·F)⌋, where H is n⁵⁰. All estimates below are integral.
-/
namespace ThinMatmul.PackedPool
variable {V F G H : Nat}

def entry (V F : Nat) := V/F * F
def available (V F G : Nat) := V/F * G
def crop (H V F G : Nat) := (H-1)*(V*G)/(H*F)

theorem entry_exact (V : Nat) (hf : 0 < F) :
    entry V F ≤ V ∧ V < entry V F + F ∧ F ∣ entry V F := by
  have h := (Nat.div_lt_iff_lt_mul hf).mp (Nat.lt_succ_self (V/F))
  rw [Nat.succ_mul] at h
  exact ⟨Nat.div_mul_le_self _ _,h,Nat.dvd_mul_left _ _⟩

theorem ideal_lower (V : Nat) (hg : 0 < G) : V ≤ V*G :=
  Nat.le_mul_of_pos_right _ hg

/-- The entry loss is less than F·G in numerator units. Relative
to V·G this is less than F/V, which is less than 1/H. -/
theorem entry_loss (hf : 0 < F) (hg : 0 < G) (room : H*F < V) :
    F*available V F G ≤ V*G ∧
    V*G < F*available V F G + F*G ∧
    H*(V*G - F*available V F G) < V*G := by
  obtain ⟨lo,hi,_⟩ := entry_exact V hf
  have a := Nat.mul_le_mul_right G lo
  have b := Nat.mul_lt_mul_of_pos_right hi hg
  rw [Nat.add_mul] at b
  have eq : F * available V F G = entry V F * G := by
    unfold entry available
    ac_rfl
  rw [eq]
  refine ⟨a,b,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left H (show V*G-entry V F*G ≤ F*G by omega))
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right room hg

/-- Exact floor inequalities. In the common denominator H·F, the
last rounding loses less than H·F, at most H·F·G. -/
theorem crop_floor (hH : 0 < H) (hf : 0 < F) (V G : Nat) :
    H*F * crop H V F G ≤ (H-1)*(V*G) ∧
    (H-1)*(V*G) < H*F * crop H V F G + H*F := by
  obtain ⟨a,b,_⟩ := entry_exact ((H-1)*(V*G)) (Nat.mul_pos hH hf)
  rw [Nat.mul_comm (H*F) (crop H V F G)]
  exact ⟨a,b⟩

theorem crop_fits (hH : 0 < H) (hf : 0 < F) (hg : 0 < G) (room : H*F < V) :
    crop H V F G ≤ available V F G := by
  have lost := (entry_loss hf hg room).2.2
  rw [Nat.mul_sub] at lost
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hH hf)
  apply Nat.le_trans (crop_floor hH hf V G).1
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc H F]
  omega

theorem floor_loss (hH : 0 < H) (hf : 0 < F) (hg : 0 < G) (room : H*F < V) :
    (H-1)*(V*G) - H*F*crop H V F G < H*F*G ∧
    (H-1)*(V*G) - H*F*crop H V F G < V*G := by
  have pos := Nat.mul_pos hH hf
  have e := (crop_floor hH hf V G).2
  have h := Nat.le_mul_of_pos_right (H*F) hg
  have z := Nat.mul_lt_mul_of_pos_right room hg
  omega

/-- The cropped size is strictly more than the fraction 1−2/H
of the ideal and does not exceed the recombined size. -/
theorem crop_bounds (hH : 2 ≤ H) (hf : 0 < F) (hg : 0 < G) (room : H*F < V) :
    (H-2)*(V*G) < H*F*crop H V F G ∧ crop H V F G ≤ available V F G := by
  have h : 0 < H := by omega
  have e := (floor_loss h hf hg room).2
  rw [show H-1 = (H-2)+1 by omega,Nat.succ_mul] at e
  exact ⟨by omega,crop_fits h hf hg room⟩

/-- Two bits per block cover all rounding and cropping costs. -/
theorem two_bits (hH : 3 ≤ H) (hf : 0 < F) (hg : 0 < G) (room : H*F < V) :
    V*G ≤ 4*(F*crop H V F G) := by
  have e := (crop_bounds (by omega : 2 ≤ H) hf hg room).1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H by omega)
  calc
    _ ≤ 4*(H-2)*(V*G) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 4*(H*F*crop H V F G) := by rw [Nat.mul_assoc 4]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt e)
    _ = _ := by ac_rfl

end ThinMatmul.PackedPool
