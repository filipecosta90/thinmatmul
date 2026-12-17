import ThinMatmul.PackedDigit

/-!
# Rounding once per leg in Lemma F.1

Keep a common denominator until each leg has finished summing. The
denominator uses only the public suffix lengths. The old squared
distance identity is scaled by B². Multiplying its numerator by two
and its denominator by B gives the factor 2B of the manuscript.
-/
namespace ThinMatmul.PackedDigit.Sum
variable {B : Int} {a : Digit}

def x (B : Int) (a : Digit) := held B (scale B a) (packed B a)
def y (B : Int) (a : Digit) := readerY B (scale B a) a.y a.k a.h
def z (B : Int) (a : Digit) := readerZ B (packed B a + a.y) a.h

def common (B : Int) : List Digit → Int
  | [] => 1
  | a::l => scale B a * common B l

def numerator (B : Int) (f : Int → Digit → Int) : List Digit → Int
  | [] => 0
  | a::l => 2*f B a * common B l + scale B a * numerator B f l

def full (B : Int) (l : List Digit) :=
  numerator B x l + numerator B y l + numerator B z l

def matchesAll (l : List Digit) := l.all (fun a => decide (a.v = a.h))

theorem common_pos (hb : 2 ≤ B) (l : List Digit) : 0 < common B l := by
  induction l with
  | nil => exact Int.zero_lt_one
  | cons a l ih => exact Int.mul_pos (scale_pos hb _) ih

theorem add_digit (l : List Digit) :
    full B (a::l) = 2*(x B a + y B a + z B a)*common B l + scale B a * full B l := by
  simp only [full,numerator]
  grind

theorem match_zero (hb : 2 ≤ B) (ha : Valid B a) (h : a.v = a.h) :
    x B a + y B a + z B a = 0 := by
  rw [x,y,z,expanded hb ha,h,Int.sub_self,distance,Int.zero_mul,Int.mul_zero]

theorem miss_bounds (hb : 2 ≤ B) (ha : Valid B a) (h : a.v ≠ a.h) :
    scale B a * (2*B) ≤ x B a + y B a + z B a ∧
    x B a + y B a + z B a ≤ scale B a * B^4 := by
  rw [x,y,z,expanded hb ha]
  obtain ⟨hv,hv'⟩ := ha.1
  obtain ⟨hh,hh'⟩ := ha.2.1
  exact distance_bounds hb (scale_pos hb _) (by omega) (by omega) (error_bounds hb _ ha.2.2)

theorem zero (hb : 2 ≤ B) (l : List Digit) (hl : ∀ a ∈ l, Valid B a)
    (eq : matchesAll l = true) : full B l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [matchesAll,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at eq
    rw [add_digit,match_zero hb (hl a (by simp)) eq.1,
      ih (fun b h => hl b (List.mem_cons_of_mem _ h)) eq.2]
    simp

theorem lower (hb : 2 ≤ B) (l : List Digit) (hl : ∀ a ∈ l, Valid B a) :
    0 ≤ full B l ∧ (matchesAll l = false → B * common B l * 4 ≤ full B l) := by
  induction l with
  | nil => exact ⟨Int.le_refl _,by simp [matchesAll]⟩
  | cons a l ih =>
    have tail := ih (fun b h => hl b (List.mem_cons_of_mem _ h))
    have ht := scale_pos hb a
    have hp := common_pos hb l
    have rest := Int.mul_nonneg (Int.le_of_lt ht) tail.1
    rw [add_digit,common]
    by_cases h : a.v = a.h
    · rw [match_zero hb (hl _ (by simp)) h,Int.mul_zero,Int.zero_mul,Int.zero_add]
      refine ⟨rest,fun miss => ?_⟩
      have e : matchesAll l = false := by simpa [matchesAll,h] using miss
      exact Int.le_trans (Int.le_of_eq (by grind))
        (Int.mul_le_mul_of_nonneg_left (tail.2 e) (Int.le_of_lt ht))
    · have head := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left (miss_bounds hb (hl a (by simp)) h).1
          (by decide : (0:Int) ≤ 2)) (Int.le_of_lt hp)
      have ge : B * (scale B a * common B l) * 4 ≤
          2*(x B a + y B a + z B a)*common B l + scale B a * full B l :=
        Int.le_trans (Int.le_of_eq (by grind)) (Int.le_trans head (by omega))
      exact ⟨Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (by omega)
        (Int.le_of_lt (Int.mul_pos ht hp))) (by decide)) ge, fun _ => ge⟩

theorem upper (hb : 2 ≤ B) (l : List Digit) (hl : ∀ a ∈ l, Valid B a) :
    full B l ≤ common B l * (2 * (l.length:Int) * B^4) := by
  induction l with
  | nil => simp [full,numerator]
  | cons a l ih =>
    have t := scale_pos hb a
    have head : x B a + y B a + z B a ≤ scale B a * B^4 := by
      by_cases h : a.v = a.h
      · rw [match_zero hb (hl a (by simp)) h]
        exact Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
      · exact (miss_bounds hb (hl a (by simp)) h).2
    have e := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left head (by decide : (0:Int) ≤ 2))
      (Int.le_of_lt (common_pos hb l))
    have f := Int.mul_le_mul_of_nonneg_left (ih (fun b h => hl b (List.mem_cons_of_mem _ h)))
      (Int.le_of_lt t)
    rw [add_digit,common,List.length_cons,Int.natCast_succ]
    exact Int.le_trans (Int.add_le_add e f) (Int.le_of_eq (by grind))

end ThinMatmul.PackedDigit.Sum
