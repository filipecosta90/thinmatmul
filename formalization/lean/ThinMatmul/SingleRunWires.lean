import ThinMatmul.SingleRunThree

/-! Exact product of the powers of B used on the three held legs. -/
namespace ThinMatmul.SingleRun
open PackedHistory (Batch width)
open PackedRestriction (Dimensions wireCount Wide)
open Population (ell)
variable {n c B : Nat} {l : List Batch}

def slice (P : Dimensions) (i : Nat) := P 0 i * P 1 i * P 2 i

theorem wire_succ (P : Dimensions) (i : Nat) :
    wireCount P (i+1) = slice P i * wireCount P i := by
  simp only [wireCount,slice,List.range_succ,List.map_append,List.prod_append,List.map_singleton,
    List.prod_singleton]
  ac_rfl

private theorem slice_cons (B : Nat) (b : Batch) (l : List Batch) (i : Nat) :
    slice (PackedRestriction.sizes B (b::l)) i =
      (if i < width B b then B else 1) * slice (PackedRestriction.sizes B l) i := by
  have cases : b.held = 0 ∨ b.held = 1 ∨ b.held = 2 := by omega
  rcases cases with h|h|h <;> by_cases e : i < width B b <;>
    simp [slice,PackedRestriction.sizes,PackedHistory.lengths,h,e,
      Nat.pow_succ] <;> ac_rfl

theorem wire_cons (B : Nat) (b : Batch) (l : List Batch) (c : Nat) :
    wireCount (PackedRestriction.sizes B (b::l)) c =
      B^min c (width B b) * wireCount (PackedRestriction.sizes B l) c := by
  induction c with
  | zero => simp [wireCount]
  | succ i ih =>
    rw [wire_succ,slice_cons,ih,wire_succ]
    split
    next h =>
      rw [Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (Nat.succ_le_of_lt h),Nat.pow_succ]
      ac_rfl
    next h =>
      rw [Nat.min_eq_right (Nat.le_of_not_gt h),Nat.min_eq_right (by omega),Nat.one_mul]
      ac_rfl

theorem wire_left (h : Wide (radix n) l c) :
    wireCount (left n l) c = (radix n)^(digits n l) := by
  induction l with
  | nil =>
    rw [show digits n [] = 0 by rfl,Nat.pow_zero]
    induction c with
    | zero => simp [wireCount]
    | succ i ih =>
      rw [wire_succ,ih (by simp [Wide])]
      simp [slice,left,PackedRestriction.sizes,PackedHistory.lengths]
  | cons b l ih =>
    unfold left at *
    rw [wire_cons,Nat.min_eq_right (h b List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),← Nat.pow_add]
    rfl

theorem wire_bound {P Q : Dimensions} {t : Nat} (h : ∀ a i, P a i ≤ t * Q a i) (c : Nat) :
    wireCount P c ≤ t^(3*c)*wireCount Q c := by
  induction c with
  | zero => simp [wireCount]
  | succ i ih =>
    rw [wire_succ,wire_succ,Nat.mul_succ,Nat.pow_add]
    have e := Nat.mul_le_mul (Nat.mul_le_mul (h 0 i) (h 1 i)) (h 2 i)
    apply Nat.le_trans (Nat.mul_le_mul e ih)
    unfold slice
    rw [show t^3=t*t*t by rw [Nat.pow_succ,Nat.pow_two]]
    exact Nat.le_of_eq (by ac_rfl)

theorem bar_bound (n : Nat) (l : List Batch) (a : Fin 3) (i : Nat) :
    PackedReserve.reserve n (out n l) a i ≤ 2^(20*ell n+2) * left n l a i := by
  have lo : left n l a i ≤ 2^(20*ell n)*left n l a i :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hi : right n l a i ≤ 2^(20*ell n)*left n l a i := by
    by_cases h : PackedHistory.lengths (radix n) l a i = 0
    · obtain ⟨x,y,_⟩ := empty_length h
      omega
    have eq := ratio h
    have large := larger n l a i
    by_cases e : a = 0
    · rw [ite_eq_left e] at large
      omega
    · rw [ite_eq_right e] at eq
      rw [eq,Nat.mul_comm]
      exact Nat.le_refl _
  have h := Nat.div_le_self (out n l a i) (n^20)
  have p : 2^(20*ell n+2) * left n l a i = 4*(2^(20*ell n) * left n l a i) := by
    rw [Nat.pow_add,Nat.mul_comm (2^(20*ell n)),Nat.mul_assoc]
  rw [p,PackedReserve.reserve,PackedReserve.bar]
  unfold out PackedRestriction.plus at *
  omega

end ThinMatmul.SingleRun
