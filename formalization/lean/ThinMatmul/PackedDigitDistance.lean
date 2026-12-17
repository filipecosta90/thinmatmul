import Std

/-!
Testing one packed digit (Lemma E.3). Instead of rationals, use
e = 2 T ε and multiply the squared-distance difference by B² T.
The sign of e is unrestricted. Omission of both endpoint digits
puts it far enough from ±T for rounding all three legs separately.
-/
namespace ThinMatmul.PackedDigit
variable {B : Int}

def Allowed (B v : Int) := 1 ≤ v ∧ v ≤ B-2

/-- Most significant digit first. -/
def value (B : Int) : List Int → Int
  | [] => 0
  | v::l => v * B^l.length + value B l

theorem suffix_bounds (_hb : 2 ≤ B) (l : List Int) (hl : ∀ a ∈ l, Allowed B a) :
    0 ≤ value B l ∧ value B l < B^l.length := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    obtain ⟨ha,ha'⟩ := hl a (by simp)
    obtain ⟨hr,hr'⟩ := ih (fun i hi => hl _ (by simp [hi]))
    have hT : 0 ≤ B^l.length := by omega
    have lo := Int.mul_le_mul_of_nonneg_right ha hT
    have hi := Int.mul_le_mul_of_nonneg_right ha' hT
    rw [value, List.length_cons, Int.pow_succ, Int.mul_comm _ B]
    rw [Int.sub_mul, Int.two_mul] at hi
    omega

def error (B : Int) (l : List Int) := 2*value B l + 1 - B^l.length

/-- The distance from the next carry and the preceding carry is
at least one block of suffixes when another digit is present. -/
theorem error_bounds (hb : 2 ≤ B) (l : List Int) (hl : ∀ a ∈ l, Allowed B a) :
    let T := B^l.length
    let e := error B l
    (-T) ≤ e ∧ e ≤ T ∧ -(B*T)+2*T ≤ B*e ∧ B*e ≤ B*T-2*T := by
  obtain ⟨hr,hr'⟩ := suffix_bounds hb l hl
  have gap : B^l.length ≤ 2*(B*value B l)+B - B^l.length ∧
      B^l.length ≤ 2*(B*(B^l.length-1-value B l))+B - B^l.length := by
    cases l with
    | nil => simp [value]; omega
    | cons a l =>
      obtain ⟨ha,ha'⟩ := hl a (by simp)
      obtain ⟨hs,hs'⟩ := suffix_bounds hb l (fun i hi => hl _ (by simp [hi]))
      have hT : 0 ≤ B^l.length := by omega
      have lo := Int.mul_le_mul_of_nonneg_right ha hT
      have hi := Int.mul_le_mul_of_nonneg_right ha' hT
      rw [Int.sub_mul, Int.two_mul] at hi
      rw [value, List.length_cons, Int.pow_succ, Int.mul_comm _ B]
      have lb := Int.mul_le_mul_of_nonneg_left
        (show B^l.length ≤ a * B^l.length + value B l by omega) (show 0 ≤ B by omega)
      have ub := Int.mul_le_mul_of_nonneg_left (show B^l.length ≤
        B*B^l.length-1-(a * B^l.length + value B l) by omega) (show 0 ≤ B by omega)
      omega
  dsimp only [error]
  rw [show B*(2*value B l+1-B^l.length) =
    2*(B*value B l)+B-B*B^l.length by grind]
  rw [show B*(B^l.length-1-value B l) = B*B^l.length-B-B*value B l by grind] at gap
  omega

/-- Numerator over the positive denominator T. -/
def distance (B T d e : Int) := B^2 * (d * (T*d+e))

theorem distance_positive {T d e : Int} (hb : 2 ≤ B) (ht : 0 < T) (hd : 1 ≤ d)
    (hd' : d ≤ B-1) (he : -(B*T)+2*T ≤ B*e) (he' : e ≤ T) :
    T*(2*B) ≤ distance B T d e ∧ distance B T d e ≤ T*B^4 := by
  have nB : 0 ≤ B := by omega
  have nT : 0 ≤ T := by omega
  have lo := Int.mul_le_mul_of_nonneg_left hd nT
  have hi := Int.mul_le_mul_of_nonneg_left hd' nT
  rw [Int.mul_sub, Int.mul_one] at hi
  have hA : 0 ≤ T*d+e := by
    apply Int.le_of_mul_le_mul_left (a:=B) _ (by omega)
    have h := Int.mul_le_mul_of_nonneg_left (show T ≤ T*d by omega) nB
    rw [Int.mul_add, Int.mul_zero]
    omega
  constructor
  · have lower : 2*T ≤ B*(T*d+e) := by
      have h := Int.mul_le_mul_of_nonneg_left (show T ≤ T*d by omega) nB
      rw [Int.mul_add]
      omega
    have lower' := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul hd lower (by omega) (by omega)) nB
    calc
      T*(2*B) = B*(1*(2*T)) := by grind
      _ ≤ B*(d*(B*(T*d+e))) := lower'
      _ = distance B T d e := by unfold distance; grind
  · have upper := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul (show d ≤ B by omega) (show T*d+e ≤ T*B by omega) hA nB)
      (show 0 ≤ B^2 from Int.pow_nonneg nB)
    exact Int.le_trans upper (Int.le_of_eq (by grind))

theorem distance_bounds {T d e : Int} (hb : 2 ≤ B) (ht : 0 < T)
    (hd : -(B-1) ≤ d ∧ d ≤ B-1) (hne : d ≠ 0)
    (he : -T ≤ e ∧ e ≤ T ∧ -(B*T)+2*T ≤ B*e ∧ B*e ≤ B*T-2*T) :
    T*(2*B) ≤ distance B T d e ∧ distance B T d e ≤ T*B^4 := by
  by_cases pos : 1 ≤ d
  · exact distance_positive hb ht pos hd.2 he.2.2.1 he.2.1
  · rw [show distance B T d e = distance B T (-d) (-e) by unfold distance; grind]
    exact distance_positive hb ht (by omega) (by omega) (by rw [Int.mul_neg]; omega) (by omega)

end ThinMatmul.PackedDigit
