import ThinMatmul.ReaderSwapLoss
import ThinMatmul.GradedMoments

/-!
# Variance of the class digit

Under the uniform digit distribution the grade is Bernoulli. On a
first move the rare class has grade zero and on a second move it has
grade one. Both give variance at most 1/u.
-/

namespace ThinMatmul.ReaderSwap
open Lean.Grind Std ThinMatmul.GradedMoments
attribute [local instance] Semiring.natCast

universe u
variable {A : Type u} [Field A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A] {n : Nat} {second : Bool}

theorem clear_right {a b c : A} (hc : 0 < c) (e : a*c ≤ b*c) : a ≤ b := by
  by_cases h : b < a
  · have := OrderedRing.mul_lt_mul_of_pos_right h hc
    grind
  · grind

theorem cast_pos (h : 0 < n) : (0:A) < (n:A) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R := A) 0 n h

def mass (second : Bool) (n : Nat) := p second n * (n+1)

theorem mass_pos (hn : 0 < n) : 0 < mass second n :=
  Nat.mul_pos (Nat.lt_trans hn (apart hn)) (Nat.succ_pos _)

theorem probability (hn : 0 < n) (second : Bool) :
    (width second second n : A) / (mass second n : A) * (mass second n : A) =
      (width second second n : A) := by
  have h := cast_pos (A := A) (mass_pos (second := second) hn)
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,CommSemiring.mul_comm _ (mass second n : A),
    Field.mul_inv_cancel (by grind),Semiring.mul_one]

def bit (A : Type u) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (hn : 0 < n) (second : Bool) : Bit A where
  p := (width second second n : A) / (mass second n : A)
  lo := by
    apply clear_right (cast_pos (mass_pos (second := second) hn))
    rw [probability hn,Semiring.zero_mul]
    exact OrderedRing.natCast_nonneg
  hi := by
    apply clear_right (cast_pos (mass_pos (second := second) hn))
    rw [probability hn,Semiring.one_mul]
    apply OrderedRing.natCast_le_natCast_of_le
    unfold mass width
    rw [← sizes]
    split <;> omega

theorem rare (hn : 0 < n) (second : Bool) :
    (bit A hn second).var * (mass second n : A) ≤ (a1 second n : A) := by
  let b := bit A hn second
  have e : b.p * (mass second n : A) = (width second second n : A) :=
    probability hn second
  have lo := b.lo
  have hi := b.hi
  have h : (0:A) ≤ 1-b.p := by grind
  have a : b.var ≤ b.p := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1-b.p ≤ 1 by grind) lo
    unfold Bit.var
    grind
  have c : b.var ≤ 1-b.p := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hi h
    unfold Bit.var
    grind
  have s : (mass second n : A) = (a0 second n : A) + (a1 second n : A) := by
    rw [mass,← sizes,Semiring.natCast_add]
  change b.var * (mass second n : A) ≤ _
  by_cases hs : second = true
  · rw [width,ite_eq_left hs] at e
    have := OrderedRing.mul_le_mul_of_nonneg_right a
      (OrderedRing.natCast_nonneg (R := A) (a := mass second n))
    grind
  · rw [width,ite_eq_right hs] at e
    have := OrderedRing.mul_le_mul_of_nonneg_right c
      (OrderedRing.natCast_nonneg (R := A) (a := mass second n))
    grind

theorem variance_digit (hn : 0 < n) (second : Bool) :
    (bit A hn second).var * ((n+1 : Nat) : A) ≤ 1 := by
  apply clear_right (cast_pos (Nat.lt_trans hn (apart (second := second) hn)))
  have h := rare (A := A) hn second
  have b : a1 second n ≤ p second n := Nat.le_add_left _ _
  have e := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ b
  rw [mass,Semiring.natCast_mul] at h
  grind

/-- Any list of moves in one interval with at most k·u₀ visits contributes
    variance at most k. -/
theorem variance_interval (u₀ k : Nat) (hu : 0 < u₀) (bits : List (Bit A))
    (size : bits.length ≤ k*u₀)
    (small : ∀ b ∈ bits, b.var * (u₀:A) ≤ 1) : variance bits ≤ (k:A) := by
  have h (bs : List (Bit A)) (ok : ∀ b ∈ bs, b.var * (u₀:A) ≤ 1) :
      variance bs * (u₀:A) ≤ (bs.length:A) := by
    induction bs with
    | nil => simp [variance,Semiring.zero_mul,Semiring.natCast_zero,Std.le_refl]
    | cons b bs ih =>
      have e := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
      have c := ok b List.mem_cons_self
      simp only [variance,List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ] at e ⊢
      grind
  apply clear_right (cast_pos hu)
  have le := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ size
  rw [Semiring.natCast_mul] at le
  exact Std.le_trans (h bits small) le

end ThinMatmul.ReaderSwap
