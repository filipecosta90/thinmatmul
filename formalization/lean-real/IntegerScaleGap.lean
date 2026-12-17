import IntegerScaleAccuracy

/-! A single integer test distinguishes two useful cases. Above the
cut the computed loss retains at least half the true gap and covers
the requested width. Below it the direct product fits the budget. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real Cascade
variable {a b W d f k w : ℕ}

def distant (a b w : ℕ) := 8*(a+b) ≤ gap a b w
instance (a b w : ℕ) : Decidable (distant a b w) :=
  inferInstanceAs (Decidable (8*(a+b) ≤ gap a b w))

noncomputable section

def trueGap (W f k : ℕ) := κ (aspect W f) - 2*aspect W k

theorem unit_gap (g : Accuracy W d f a b) (hk : 0 < k) (h : 0 < trueGap W f k) :
    trueGap W f k ≤ 1 ∧ 0 ≤ aspect W k ∧ aspect W k ≤ 1 ∧ bits k ≤ radius W := by
  have p : 0 < bits W := zero_lt_one.trans_le g.large
  have q : 0 ≤ aspect W k := div_nonneg (bits_nonneg hk) p.le
  have bound : κ (aspect W f) ≤ 1 := by unfold κ; nlinarith [sq_nonneg (aspect W f - 1/2)]
  unfold trueGap at *
  refine ⟨by linarith, q, by linarith,?_⟩
  have eq : aspect W k*bits W = bits k := div_mul_cancel₀ _ p.ne'
  unfold radius
  linarith only [eq,mul_le_mul_of_nonneg_right (show 2*aspect W k ≤ 1 by linarith) p.le]

theorem compare (g : Accuracy W d f a b) (hk : 0 < k) (h : 0 < trueGap W f k)
    (ew : w = digits W k+1) :
    trueGap W f k ≤ loss a b w + 8/((a:ℝ)+b) ∧
      aspect W k ≤ (w:ℝ)/((a:ℝ)+b) := by
  have tp : 0 < (a:ℝ)+b := by exact_mod_cast g.den
  have p : 0 < bits W := zero_lt_one.trans_le g.large
  obtain ⟨_,kp,ku,_⟩ := unit_gap g hk h
  have near : κ (aspect W f) - κ (ratio a b) ≤ 2/((a:ℝ)+b) := by
    have u : |1-aspect W f-ratio a b| ≤ 1 :=
      abs_le.mpr (by constructor <;> linarith [g.true_unit,g.unit])
    have v := mul_le_mul g.near u (abs_nonneg _) (by positivity)
    rw [← abs_mul,mul_one] at v
    have e := (abs_le.mp v).1
    unfold κ
    rw [show (2:ℝ)/((a:ℝ)+b) = 2*(1/((a:ℝ)+b)) by ring]
    linarith only [e]
  have eq : aspect W k*bits W = bits k := div_mul_cancel₀ _ p.ne'
  have low : aspect W k*((a:ℝ)+b) ≤ w := by
    rw [ew,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left g.high kp).trans
    rw [mul_left_comm,eq]
    exact (digits_spec W hk).2.le
  have high : (w:ℝ)/((a:ℝ)+b) - aspect W k ≤ 3/((a:ℝ)+b) := by
    rw [div_sub' tp.ne',div_le_div_iff_of_pos_right tp,ew,Nat.cast_add,Nat.cast_one]
    linarith only [congrArg ((precision W:ℝ)*·) eq,ku,(digits_spec W hk).1,
      mul_le_mul_of_nonneg_left g.error kp]
  refine ⟨?_,(le_div_iff₀ tp).mpr low⟩
  have trunc : κ (ratio a b) - 2*((w:ℝ)/((a:ℝ)+b)) ≤ loss a b w := by
    have z : a*b ≤ a*b-w*(a+b)+w*(a+b) := by omega
    have c : (a:ℝ)*b ≤ ((a*b-w*(a+b):ℕ):ℝ)+w*((a:ℝ)+b) := by exact_mod_cast z
    unfold κ ratio loss gap denominator
    push_cast
    field_simp
    linarith only [c]
  unfold trueGap
  rw [show (8:ℝ)/((a:ℝ)+b) = 2/((a:ℝ)+b)+2*(3/((a:ℝ)+b)) by ring]
  linarith only [near,high,trunc]

theorem far (g : Accuracy W d f a b) (hk : 0 < k) (h : 0 < trueGap W f k)
    (ew : w = digits W k+1) (ok : distant a b w) :
    w*(a+b) < a*b ∧ trueGap W f k ≤ 2*loss a b w ∧
      k ≤ columns (ratio a b) (radius W) (loss a b w) := by
  have tp : 0 < (a:ℝ)+b := by exact_mod_cast g.den
  have p : 0 < bits W := zero_lt_one.trans_le g.large
  obtain ⟨cmp,fit⟩ := compare g hk h ew
  have z : 8*((a:ℝ)+b) ≤ gap a b w := by exact_mod_cast (show 8*(a+b) ≤ gap a b w from ok)
  have bound : 8/((a:ℝ)+b) ≤ loss a b w := by
    unfold loss denominator
    push_cast
    field_simp
    exact z
  have room : w*(a+b) < a*b := by unfold distant gap at ok; have := g.den; omega
  refine ⟨room,by linarith,?_⟩
  apply Nat.le_floor
  rw [←Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : 0 < (k:ℝ))]
  have eq : (κ (ratio a b)-loss a b w) = 2*((w:ℝ)/((a:ℝ)+b)) := by
    have e := (loss_pos room).2.2.2
    unfold size at e
    field_simp
    linarith only [e]
  have id : aspect W k*bits W = bits k := div_mul_cancel₀ _ p.ne'
  change bits k ≤ _
  rw [eq,radius]
  linarith only [id,mul_le_mul_of_nonneg_right fit p.le]

theorem close (g : Accuracy W d f a b) (wp : 0 < W) (hk : 0 < k) (h : 0 < trueGap W f k)
    (ew : w = digits W k+1) (ok : ¬ distant a b w) :
    trueGap W f k * radius W ≤ 8 := by
  have tp : 0 < (a:ℝ)+b := by exact_mod_cast g.den
  have p : 0 < bits W := zero_lt_one.trans_le g.large
  have z : (gap a b w:ℝ) < 8*((a:ℝ)+b) := by
    exact_mod_cast (not_le.mp ok : gap a b w < 8*(a+b))
  have bound : loss a b w < 8/((a:ℝ)+b) := by
    unfold loss denominator
    push_cast
    field_simp
    linarith only [z]
  have cmp := (compare g hk h ew).1
  have v : trueGap W f k ≤ 16 / ((a:ℝ)+b) := by
    rw [show (16:ℝ) = 8+8 by norm_num,add_div]
    linarith
  have W1 : (1:ℝ) ≤ W := by exact_mod_cast wp
  have q : bits W ≤ (a:ℝ)+b := by linarith only [p,g.low,le_mul_of_one_le_left p.le W1]
  unfold radius
  linarith only [(le_div_iff₀ tp).mp v,mul_le_mul_of_nonneg_left q h.le]

end
end ThinMatmul.IntegerScale
