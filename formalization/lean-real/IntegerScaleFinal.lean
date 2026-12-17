import IntegerScaleDispatch

/-! A fixed set of integer parameters works for every shape in a compact
interval of log aspect ratios. The bounds below cover the linear searches
and the powers needed in the aspect and side tests. They do not bound
the time to synthesize a list of bilinear forms. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real
variable {a b W d f k w : ℕ}

structure Budget (p : Parameters) (W d f k : ℕ) : Prop where
  rows : d ≤ W
  cols : f ≤ W
  width : k ≤ W
  precision_bound : precision W ≤ 4*W^2
  sides : digits W d + digits W f ≤ 4*W^2
  inner : digits W k + 1 ≤ 4*W^2+1
  search : upper p.H p.j (digits W d) (digits W f) (digits W k+1) ≤
    (p.H+p.j+2)*(4*W^2)^2
  powers : ∀ i ≤ W, ∀ e ≤ 4*W^2, i^e ≤ 2^(4*W^3)

theorem bits_le (wp : 0 < W) : bits W ≤ (W:ℝ) := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ)<W)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n:=W)).le

theorem upper_le (H j a b w : ℕ) : upper H j a b w ≤ (H+j+2)*(a+b)^2 := by
  have g : gap a b w ≤ 2*(a+b)^2 := by
    rw [gap,pow_two]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
  rw [upper,denominator,add_mul (H+j) 2]
  exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.add_le_add_left g _))

theorem power_bound (i : ℕ) (hi : i ≤ W) (e : ℕ) (he : e ≤ 4*W^2) :
    i^e ≤ 2^(4*W^3) := by
  have h := hi.trans (Nat.lt_two_pow_self (n:=W)).le
  apply (Nat.pow_le_pow_left h e).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left W he).trans (by ring_nf; exact le_rfl))

theorem budget (p : Parameters) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k)
    (g : Accuracy W d f (digits W d) (digits W f)) (hw : W = d*f)
    (h : 0 < trueGap W f k) : Budget p W d f k := by
  have wp : 0 < W := hw ▸ Nat.mul_pos hd hf
  have low := (unit_gap g hk h).2.2.2
  have law : bits k ≤ bits W := by unfold radius at low; linarith [g.large]
  have cap : k ≤ W := by
    have l := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<k)).mp law
    rw [bits,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at l
    exact_mod_cast l
  have den : (precision W:ℝ)*bits W ≤ 4*(W:ℝ)^2 := by
    rw [precision,Nat.cast_mul,Nat.cast_ofNat,pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (bits_le wp) (by positivity)
  have s : digits W d + digits W f ≤ 4*W^2 := by exact_mod_cast g.high.trans den
  have t : digits W k ≤ 4*W^2 := by
    exact_mod_cast (digits_spec W hk).1.trans
      ((mul_le_mul_of_nonneg_left law (Nat.cast_nonneg _)).trans den)
  exact ⟨hw ▸ Nat.le_mul_of_pos_right d hf,hw ▸ Nat.le_mul_of_pos_left f hd,cap,
    Nat.mul_le_mul_left 4 ((Nat.le_mul_of_pos_left W wp).trans (by rw [pow_two])),
    s,Nat.add_le_add_right t _,(upper_le ..).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s 2)),power_bound⟩

theorem integer_scales {σ : ℝ} (hs : 0 < σ) (hh : σ ≤ 1/2) :
    ∃ p : Parameters, ∃ A C K : ℝ, Settings p σ A C K ∧ 1 ≤ price p ∧ 1 ≤ saving p ∧
    ∀ d f k : ℕ, 0 < d → 0 < f → 0 < k → 2 ≤ d*f →
    σ ≤ aspect (d*f) f → aspect (d*f) f ≤ 1-σ → 0 < trueGap (d*f) f k →
    let W := d*f
    Budget p W d f k ∧ Uses p (digits W d) (digits W f) W A C K (choose p d f k) ∧
    Program W d f k (price p) (saving p) := by
  obtain ⟨p,A,C,K,ok⟩ := settings hs hh
  refine ⟨p,A,C,K,ok,(costs p).1,(costs p).2.1,?_⟩
  intro d f k hd hf hk hw lo hi h W
  have g := coverage hd hf W rfl hw (digits W d) (digits W f) rfl rfl
  exact ⟨budget p hd hf hk g rfl h,
    dispatch hs ok g (Nat.mul_pos hd hf) rfl hk (w:=digits W k+1) rfl lo hi h⟩

end ThinMatmul.IntegerScale
