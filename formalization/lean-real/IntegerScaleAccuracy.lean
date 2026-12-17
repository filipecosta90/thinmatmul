import IntegerScaleDigits

/-! Error in the computed aspect ratio and side coverage. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real Cascade
noncomputable section
variable {a b W d f k : ℕ}

structure Accuracy (W d f a b : ℕ) : Prop where
  large : 1 ≤ bits W
  den : 0 < a+b
  low : 2*(W:ℝ)*bits W ≤ (a:ℝ)+b
  high : (a:ℝ)+b ≤ precision W*bits W
  error : precision W*bits W ≤ (a:ℝ)+b+2
  true_unit : 0 ≤ aspect W f ∧ aspect W f ≤ 1
  unit : 0 ≤ ratio a b ∧ ratio a b ≤ 1
  near : |ratio a b - aspect W f| ≤ 1/((a:ℝ)+b)
  row : d ≤ side (2*(1-ratio a b)) (radius W)
  col : f ≤ side (2*ratio a b) (radius W)

theorem coverage (hd : 0 < d) (hf : 0 < f) (W : ℕ) (hw : W = d*f)
    (p : 2 ≤ W) (a b : ℕ) (ea : a = digits W d) (eb : b = digits W f) :
    Accuracy W d f a b := by
  have sum : bits W = bits d + bits f := by rw [hw,bits_sum hd hf]
  have v := bits_large p
  have vp : 0 < bits W := by linarith
  have pw : (1:ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by omega)
  have c := digits_spec W hd
  have e := digits_spec W hf
  rw [←ea] at c
  rw [←eb] at e
  have eq : precision W*bits W = (precision W:ℝ)*bits d + precision W*bits f := by
    rw [sum,mul_add]
  have high : (a:ℝ)+b ≤ precision W*bits W := by linarith only [eq,c.1,e.1]
  have small : precision W*bits W ≤ (a:ℝ)+b+2 := by linarith only [eq,c.2,e.2]
  have low : 2*(W:ℝ)*bits W ≤ (a:ℝ)+b := by
    have h := small
    rw [precision,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith only [h,one_le_mul_of_one_le_of_one_le pw v]
  have pos : 0 < (a:ℝ)+b := lt_of_lt_of_le (by positivity) low
  have hp : 0 ≤ aspect W f := div_nonneg (bits_nonneg hf) vp.le
  have h1 : aspect W f ≤ 1 := (div_le_one vp).mpr (by linarith [bits_nonneg hd])
  have rp : 0 ≤ ratio a b := by unfold ratio; positivity
  have r1 : ratio a b ≤ 1 := (div_le_one pos).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have near : |ratio a b - aspect W f| ≤ 1/((a:ℝ)+b) := by
    have lhs : ratio a b*((a:ℝ)+b) = b := div_mul_cancel₀ _ pos.ne'
    have side : aspect W f*bits W = bits f := div_mul_cancel₀ _ vp.ne'
    have opp : aspect W f*bits d = (1-aspect W f)*bits f := by rw [sum] at side; linarith
    have id : (ratio a b - aspect W f)*((a:ℝ)+b) =
      aspect W f*(precision W*bits d-a) - (1-aspect W f)*(precision W*bits f-b) := by
      linarith only [lhs,congrArg ((precision W:ℝ)*·) opp]
    rw [le_div_iff₀ pos, ←abs_of_pos pos,←abs_mul,id,abs_le]
    constructor <;> linarith only [hp,h1,
      mul_le_mul_of_nonneg_left c.1 hp,mul_le_mul_of_nonneg_left c.2.le hp,
      mul_le_mul_of_nonneg_left e.1 (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left e.2.le (sub_nonneg.mpr h1)]
  have diff : |ratio a b*bits W - bits f| * (W:ℝ) < 1 := by
    have side : aspect W f*bits W = bits f := div_mul_cancel₀ _ vp.ne'
    rw [←side,←sub_mul,abs_mul,abs_of_pos vp,mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right near (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ pos]
    linarith only [pos,low]
  have d' : (d:ℝ) ≤ W := by exact_mod_cast (hw ▸ Nat.le_mul_of_pos_right d hf : d ≤ W)
  have f' : (f:ℝ) ≤ W := by exact_mod_cast (hw ▸ Nat.le_mul_of_pos_left f hd : f ≤ W)
  refine ⟨v,by exact_mod_cast pos,low,high,small,⟨hp,h1⟩,⟨rp,r1⟩,near,?_,?_⟩
  · apply side_cover hd
    unfold radius
    apply lt_of_le_of_lt _ diff
    apply mul_le_mul _ d' (by positivity) (abs_nonneg _)
    linarith only [sum,le_abs_self (ratio a b*bits W-bits f)]
  · apply side_cover hf
    unfold radius
    apply lt_of_le_of_lt _ diff
    apply mul_le_mul _ f' (by positivity) (abs_nonneg _)
    linarith only [neg_le_abs (ratio a b*bits W-bits f)]

end
end ThinMatmul.IntegerScale
