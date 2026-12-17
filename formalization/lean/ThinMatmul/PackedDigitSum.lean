import ThinMatmul.PackedDigitAggregate

/-!
# Testing packed digits, Lemma F.1

All j proposals share three floors. The test is valid for j ≤ B
and uses triples of residues modulo 8 B⁴. No upper bound on an
individual unreduced leg is required.
-/
namespace ThinMatmul.PackedDigit.Sum

def leg (B : Int) (f : Int → Digit → Int) (l : List Digit) :=
  numerator B f l / (B * common B l)

def total (B : Int) (l : List Digit) := leg B x l + leg B y l + leg B z l

def modulus (B : Nat) := 8*B^4

def accept (M s : Int) : Bool := decide (s % M = 0 ∨ M ≤ s % M + 2)

def check (B : Nat) (r : Triple) := accept (modulus B) (r.1 + r.2.1 + r.2.2)

def schedule (B : Nat) := copies 0 (modulus B) (check B)

def residues (B : Nat) (l : List Digit) : Triple :=
  (leg B x l % modulus B,leg B y l % modulus B,leg B z l % modulus B)

def test (B : Nat) (l : List Digit) := (schedule B).count (residues B l)

theorem rounded {B : Int} (hb : 2 ≤ B) (l : List Digit) (hj : (l.length:Int) ≤ B)
    (hl : ∀ a ∈ l, Valid B a) :
    if matchesAll l then -2 ≤ total B l ∧ total B l ≤ 0
    else 1 ≤ total B l ∧ total B l ≤ 4*B^4 := by
  have hp := common_pos hb l
  have ht := Int.mul_pos (show 0 < B by omega) hp
  have f : (B*common B l)*total B l ≤ full B l ∧
      full B l < (B*common B l)*(total B l+3) := floor_three _ _ _ _ ht
  split
  · rename_i h
    rw [zero hb l hl h] at f
    have lo := Int.lt_of_mul_lt_mul_left
      (show B*common B l*0 < B*common B l*(total B l+3) by simpa using f.2) (by omega)
    exact ⟨by omega,Int.le_of_mul_le_mul_left (by simpa using f.1) ht⟩
  · rename_i h
    have lo := Int.lt_of_mul_lt_mul_left
      (Int.lt_of_le_of_lt ((lower hb l hl).2 (by simpa using h)) f.2) (by omega)
    have hi : full B l ≤ B*common B l*(4*B^4) := by
      have small := Int.mul_le_mul_of_nonneg_right
        (show 2*(l.length:Int) ≤ 4*B by omega) (show 0 ≤ B^4 from Int.pow_nonneg (by omega))
      exact Int.le_trans (upper hb l hl) (Int.le_trans
        (Int.mul_le_mul_of_nonneg_left small (by omega)) (Int.le_of_eq (by grind)))
    exact ⟨by omega,Int.le_of_mul_le_mul_left (Int.le_trans f.1 hi) ht⟩

theorem accept_iff (B : Nat) (hb : 2 ≤ B) (l : List Digit) (hj : l.length ≤ B)
    (hl : ∀ a ∈ l, Valid B a) :
    accept (modulus B) (total B l) = matchesAll l := by
  have bound := rounded (B := B) (by omega) l (by omega) hl
  have big : (2:Int) ≤ (B:Int)^4 := by
    have := Int.pow_lt_pow_of_lt (a := (B:Int)) (by omega) (show 1 < 4 by decide)
    rw [Int.pow_one] at this
    omega
  have eq : (modulus B:Int) = 8*(B:Int)^4 := by simp [modulus]
  generalize total (B:Int) l = s at *
  cases eqm : matchesAll l <;> simp [eqm] at bound
  · rw [accept,Int.emod_eq_of_lt (by omega) (by omega),decide_eq_false_iff_not]
    omega
  · rw [accept,decide_eq_true_eq]
    by_cases h : s = 0
    · rw [h,Int.zero_emod]; exact .inl rfl
    have e : s % (modulus B:Int) = s + modulus B :=
      ((Int.ediv_emod_unique (q:=-1) (b:=(modulus B:Int)) (by omega)).mpr
        ⟨by rw [Int.mul_neg, Int.mul_one]; omega, by omega, by omega⟩).2
    omega

theorem correct (B : Nat) (hb : 2 ≤ B) (l : List Digit) (hj : l.length ≤ B)
    (hl : ∀ a ∈ l, Valid B a) :
    test B l = if l.all (fun a => decide (a.v = a.h)) then 1 else 0 := by
  have p : (0:Int) < modulus B := Int.ofNat_lt.mpr (Nat.mul_pos (by decide)
    (Nat.pow_pos (by omega)))
  have h (i : Int) : 0 ≤ i % (modulus B:Int) ∧ i % (modulus B:Int) < 0 + (modulus B:Int) :=
    ⟨Int.emod_nonneg _ (by omega),by rw [Int.zero_add]; exact Int.emod_lt_of_pos _ p⟩
  have e : check B (residues B l) = matchesAll l := by
    rw [← accept_iff B hb l hj hl]
    apply Bool.eq_iff_iff.mpr
    simp only [check,residues,accept,decide_eq_true_eq,mod_triple,total]
    exact (decide_eq_true_iff).symm
  unfold test schedule
  rw [show (copies 0 (modulus B) (check B)).count (residues B l) =
      if check B (residues B l) then 1 else 0 from copies_count _ (h _) (h _) (h _),e]
  rfl

theorem testing_packed_digits (B : Nat) (hb : 2 ≤ B) :
    (schedule B).length ≤ (8*B^4)^3 ∧
    ∀ l : List Digit, l.length ≤ B → (∀ a ∈ l, Valid B a) →
      test B l = if l.all (fun a => decide (a.v = a.h)) then 1 else 0 :=
  ⟨copies_length _ _ _,correct B hb⟩

end ThinMatmul.PackedDigit.Sum
