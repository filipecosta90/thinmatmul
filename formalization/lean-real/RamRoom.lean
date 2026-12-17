import RamCode
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}


structure Room (h C B : ℕ) : Prop where
  hpos : 0 < h
  Cpos : 0 < C
  tiny : 16 < B
  digits : 4*2^(C*h) < B
  table : productSize h C < B

variable {W : ℕ}

namespace Room
variable (b : Room h C W)

include b
theorem cap : 2^(C*h) < W := by have := b.digits;omega

theorem unit : 2^h < W :=
  (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ b.Cpos)).trans_lt b.cap

theorem short : C*2^h < W := by
  refine Nat.lt_of_le_of_lt ?_ b.table
  exact (Nat.mul_le_mul_right (2^h) (Nat.le_mul_of_pos_right _ b.Cpos)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end Room

variable [AddCommGroup A] {l : List (Digit A)}

theorem packed_lt (fit : lengthBits 1 l ≤ C*h) (x : A) :
    load 1 x l < 2^(C*h) := (load_bound ..).trans_le (Nat.pow_le_pow_right (by decide) fit)

theorem constants_lt (fit : lengthBits 1 l ≤ C*h) :
    package 1 Digit.m l < 2^(C*h) ∧ package 1 offset l < 2^(C*h) := by
  have hi : ∀ a : Digit A, a.m < 2^Digit.span 1 a ∧ offset a < 2^Digit.span 1 a := by
    intro a
    have := (width_bounds a.large).1
    have := Nat.two_pow_pos (width a.m)
    unfold Digit.span offset
    rw [pow_succ];omega
  exact ⟨(package_bound _ _ _ (fun a _ => (hi a).1)).trans_le (Nat.pow_le_pow_right (by decide) fit),
    (package_bound _ _ _ (fun a _ => (hi a).2)).trans_le (Nat.pow_le_pow_right (by decide) fit)⟩

theorem route_tail (p q : ℕ) (f : Digit A → ℕ → ℕ) (l : List (Digit A))
    (i : ℕ) (hi : lengthBits p l ≤ i) : route p q f l i = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [len_cons] at hi
    rw [route,ite_eq_right (by omega : ¬ i < Digit.span p a),ih _ (by omega),mul_zero]

theorem scan_restrict (f : ℕ → ℕ) (x : ℕ) (fit : n ≤ N)
    (outside : ∀ i, n ≤ i → f i = 0) : scan N f x = scan n f x := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [scan,Finset.sum_range_add]
  have e (i : ℕ) : f (n+i) = 0 := outside _ (Nat.le_add_right ..)
  simp [e,scan]

theorem route_mask (l : List (Digit A)) (x : ℕ) :
    scan (lengthBits 1 l) (route 1 1 mask l) x < 2^lengthBits 1 l := by
  induction l generalizing x with
  | nil => simp [scan]
  | cons a l ih =>
    let w := Digit.span 1 a
    let z := x / 2^w
    let d := x % 2^w
    have cap : d < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
    have eq : x = 2^w*z+d := by rw [Nat.add_comm];exact (Nat.mod_add_div ..).symm
    conv => lhs;arg 3;rw [eq]
    rw [len_cons,scan_split _ _ cap,pow_add]
    have first : scan w (route 1 1 mask (a::l)) d = scan w (mask a) d :=
      scan_congr _ (fun i hi => by rw [route,ite_eq_left hi])
    have low : scan w (mask a) d < 2^w := by
      unfold mask w
      rw [Digit.span,scan_single _ _ _ (Nat.lt_succ_self _),pow_succ]
      have := (width_bounds a.large).1
      have := a.positive
      split <;> omega
    have last : scan (lengthBits 1 l) (fun i => route 1 1 mask (a::l) (w+i)) z =
        2^w * scan (lengthBits 1 l) (route 1 1 mask l) z := by
      simp only [w,scan,route,Nat.not_lt.mpr (Nat.le_add_right _ _),↓reduceIte,
        Nat.add_sub_cancel_left,Finset.mul_sum,mul_ite,mul_zero]
    rw [first,last,add_comm]
    exact (Nat.add_lt_add_left low _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (ih z))

theorem scatter_mask (fit : lengthBits 1 l ≤ C*h) (x : ℕ) :
    scatter h C (correction h C l) x < 2^(C*h) := by
  have eq : scatter h C (correction h C l) x =
      scan (C*h) (route 1 1 mask l) x := by
    rw [scan_parts]
    apply Finset.sum_congr rfl
    intro i hi
    have h₁ := slice_bound h i x
    have small := pair_lt (Finset.mem_range.mp hi) h₁
    rw [correction,scatterTable,read_cell small,(unpair h₁).1,(unpair h₁).2]
  rw [eq,scan_restrict _ _ fit (route_tail 1 1 mask l)]
  exact (route_mask l x).trans_le (Nat.pow_le_pow_right (by decide) fit)

end ThinMatmul.WordRAM
