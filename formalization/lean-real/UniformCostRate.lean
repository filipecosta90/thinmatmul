import UniformCost

/-! Conversion to the binary work estimate, including the cost of
dividing by a word length in the packed bound. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.WordRAM.Uniform
open Real Cascade
noncomputable section

theorem transition_times (U A E : ℝ) (hu : 0<U) (ha : 0≤A) (he : 0≤E) :
    ∃ R : ℝ, 0≤R ∧ ∀ ε x : ℝ, 0<ε → ε≤1 → 2≤x → x≤U*penalty ε/ε →
      A*2^((2+E*(logb 2 x/x)^(2/5:ℝ))*x)*x ≤
        2^(R*penalty ε)*(2^(2*x)) := by
  obtain ⟨B,hb,bill⟩ := transition U hu
  have al : 0≤logb 2 (A+1) := logb_nonneg (by norm_num) (by linarith)
  refine ⟨logb 2 (A+1)+(E+1)*B,by positivity,?_⟩
  intro ε x hε top hx fit
  have p := penalty_one hε top
  have xp : 0<x := by linarith
  have l : 0≤logb 2 x := logb_nonneg (by norm_num) (by linarith)
  have q : 0≤x*(logb 2 x/x)^(2/5:ℝ) := by positivity
  have adv := bill ε x hε top hx fit
  have exponent :
      logb 2 (A+1)+((2+E*(logb 2 x/x)^(2/5:ℝ))*x)+logb 2 x ≤
        (logb 2 (A+1)+(E+1)*B)*penalty ε+2*x := by
    linarith only [adv,q,mul_nonneg he l,le_mul_of_one_le_right al p,
      mul_le_mul_of_nonneg_left adv he]
  have a : A ≤ (2:ℝ)^logb 2 (A+1) := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    linarith
  calc
    _ ≤ (2:ℝ)^logb 2 (A+1)*2^((2+E*(logb 2 x/x)^(2/5:ℝ))*x)*2^logb 2 x := by
      rw [Real.rpow_logb (x:=x) (by norm_num) (by norm_num) xp]
      gcongr
    _ ≤ _ := by
      rw [←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent

theorem transition_rate (U A E : ℝ) (hu : 0<U) (ha : 0≤A) (he : 0≤E) :
    ∃ R : ℝ, 0≤R ∧ ∀ ε x q : ℝ, 0<ε → ε≤1 → 2≤x → x≤U*penalty ε/ε → 1≤q →
      A*2^((2+E*(logb 2 x/x)^(2/5:ℝ))*x) ≤
        2^(R*penalty ε)*(2^(2*x)*q/x) := by
  obtain ⟨R,pos,ok⟩ := transition_times U A E hu ha he
  refine ⟨R,pos,?_⟩
  intro ε x q hε top hx fit hq
  rw [←mul_div_assoc,le_div_iff₀ (by linarith : 0<x),←mul_assoc]
  exact (ok ε x hε top hx fit).trans (le_mul_of_one_le_right (by positivity) hq)

theorem transition_plain (U A E : ℝ) (hu : 0<U) (ha : 0≤A) (he : 0≤E) :
    ∃ R : ℝ, 0≤R ∧ ∀ ε x : ℝ, 0<ε → ε≤1 → 2≤x → x≤U*penalty ε/ε →
      A*2^((2+E*(logb 2 x/x)^(2/5:ℝ))*x) ≤
        2^(R*penalty ε)*2^(2*x) := by
  obtain ⟨R,pos,ok⟩ := transition_times U A E hu ha he
  refine ⟨R,pos,?_⟩
  intro ε x hε top hx fit
  exact (le_mul_of_one_le_right (by positivity) (show 1≤x by linarith)).trans (ok ε x hε top hx fit)

theorem pow_area {n : ℕ} {a b : ℝ} (hn : 0<n) (h : a+b=2) :
    (2:ℝ)^(2*logb 2 (n:ℝ)) ≤ (⌈(n:ℝ)^a⌉₊:ℝ)*⌈(n:ℝ)^b⌉₊ := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  calc
    _ = (n:ℝ)^(a+b) := by
      rw [mul_comm (2:ℝ) (logb 2 (n:ℝ)),Real.rpow_mul (by norm_num : (0:ℝ)≤2),
        Real.rpow_logb (by norm_num) (by norm_num) hp,h]
    _ ≤ _ := by
      rw [Real.rpow_add hp]
      exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)

end

end ThinMatmul.WordRAM.Uniform
