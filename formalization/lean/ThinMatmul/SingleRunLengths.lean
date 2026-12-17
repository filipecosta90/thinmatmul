import ThinMatmul.SingleRunDigits
import ThinMatmul.PackedReserve

/-!
# The two convolution lengths

Use the longer dimension on X. A column with no digits on a given
leg is a trivial convolution of length one. The expansion from the
larger dimension to the reserved length is bounded twice by the same
factor (1 + n⁻²⁰), including the integer floor in the reservation.
-/
namespace ThinMatmul.SingleRun
open Population (ell ell_lower)
open PackedHistory (Batch lengths)
open PackedRestriction (Dimensions plus)
variable {n : Nat} {l : List Batch} {a : Fin 3} {i : Nat}

def left (n : Nat) (l : List Batch) := PackedRestriction.sizes (radix n) l
def right (n : Nat) (l : List Batch) : Dimensions := fun a i =>
  if lengths (radix n) l a i = 0 then 1 else
  if a = 0 then 2^(40*ell n * lengths (radix n) l a i - 20*ell n)
  else left n l a i * 2^(20*ell n)

def out (n : Nat) (l : List Batch) := plus (left n l) (right n l)

theorem empty_length (h : lengths (radix n) l a i = 0) :
    left n l a i = 1 ∧ right n l a i = 1 ∧ out n l a i = 1 := by
  simp [left,right,out,plus,PackedRestriction.sizes,h]

theorem positive (n : Nat) (l : List Batch) (a : Fin 3) (i : Nat) :
    0 < left n l a i ∧ 0 < right n l a i := by
  have p : 0 < left n l a i := Nat.pow_pos (Nat.two_pow_pos _)
  refine ⟨p,?_⟩
  unfold right
  split
  · decide
  split
  · exact Nat.two_pow_pos _
  · exact Nat.mul_pos p (Nat.two_pow_pos _)

theorem ratio (h : lengths (radix n) l a i ≠ 0) :
    if a = 0 then left n l a i = right n l a i * 2^(20*ell n)
    else right n l a i = left n l a i * 2^(20*ell n) := by
  split
  next e =>
    have bound : 20*ell n ≤ 40*ell n * lengths (radix n) l a i :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))
    rw [right,ite_eq_right h,ite_eq_left e,← Nat.pow_add,Nat.sub_add_cancel bound]
    exact (Nat.pow_mul 2 _ _).symm
  next e => rw [right,ite_eq_right h,ite_eq_right e]

theorem larger (n : Nat) (l : List Batch) (a : Fin 3) (i : Nat) :
    if a = 0 then right n l a i ≤ left n l a i else left n l a i ≤ right n l a i := by
  by_cases h : lengths (radix n) l a i = 0
  · obtain ⟨x,y,_⟩ := empty_length h
    simp [x,y]
  have e := ratio h
  split <;> split at e <;> first | contradiction | rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private theorem close {x y t b : Nat} (e : x = y*b) (bound : t ≤ b) :
    (x+y-1)*t ≤ (t+1)*max x y := by
  have h : y*t ≤ x := by rw [e]; exact Nat.mul_le_mul_left _ bound
  calc
    _ ≤ (x+y)*t := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ (t+1)*x := by rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm t]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)

theorem relative (n : Nat) (l : List Batch) (a : Fin 3) (i : Nat) :
    out n l a i * n^20 ≤ (n^20+1)*max (left n l a i) (right n l a i) := by
  by_cases h : lengths (radix n) l a i = 0
  · obtain ⟨x,y,z⟩ := empty_length h
    simp [x,y,z]
  have bound : n^20 ≤ 2^(20*ell n) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (ell_lower n) _
  have e := ratio h
  unfold out plus
  split at e
  · exact close e bound
  · rw [Nat.add_comm (left n l a i),Nat.max_comm]
    exact close e bound

theorem reserve_relative (hn : 0 < n) (l : List Batch) (a : Fin 3) (i : Nat) :
    PackedReserve.bar n (out n l a i) * (n^20)^2 ≤
      (n^20+1)^2 * max (left n l a i) (right n l a i) := by
  have bound := (PackedReserve.bar_iff hn (out n l a i) _).mp (Nat.le_refl _)
  rw [Nat.pow_two,Nat.pow_two,← Nat.mul_assoc,Nat.mul_assoc (n^20+1)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (relative _ _ _ _)

end ThinMatmul.SingleRun
