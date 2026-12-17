import UniformCostRate

/-! The gap appears only in a natural constant compiled into the
program. Compare the low bits first, retaining the comparison of the
already visited suffix. The first exhausted tape stops the scan. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ThinMatmul.WordRAM.Uniform
open Real Cascade Filter

noncomputable def cut (U ε : ℝ) := ⌈U*penalty ε/ε⌉₊

/-- A canonical low-end-first bit tape, with an empty tape for zero. -/
def binary (v : ℕ) : List Bool :=
  if h : v = 0 then [] else decide (v%2 = 1) :: binary (v/2)
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem binary_pos {v : ℕ} (h : 0<v) :
    binary v = decide (v%2=1) :: binary (v/2) := by
  rw [binary,dite_eq_right h.ne']

@[simp] theorem binary_zero : binary 0 = [] := by
  rw [binary,dite_eq_left rfl]

theorem binary_width (v : ℕ) :
    (binary v).length = if v=0 then 0 else v.log2+1 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases h : v=0
    · simp [h]
    have p : 0<v := by omega
    rw [binary_pos p,List.length_cons,ih _ (Nat.div_lt_self p (by decide)),ite_eq_right h,
      Nat.log2_def v]
    split_ifs <;> omega

/-- One pair of bit reads, equality and the comparison-state update
cost at most eight operations. The final blank tests cost two. -/
def walk : List Bool → List Bool → Bool → Bool × ℕ
  | [],[],state => (state,2)
  | [],_::_,_ => (true,2)
  | _::_,[],_ => (false,2)
  | a::as,b::bs,state =>
    let next := walk as bs (if a=b then state else b)
    (next.1,next.2+8)

theorem walk_fee (a b : List Bool) (state : Bool) :
    (walk a b state).2 = 8*min a.length b.length+2 := by
  induction b generalizing a state with
  | nil => cases a <;> simp [walk]
  | cons h t ih =>
    cases a with
    | nil => simp [walk]
    | cons x l =>
      rw [walk]
      simp only [ih,List.length_cons]
      omega

theorem walk_prefix (a b : List Bool) (state : Bool) :
    walk (a.take (b.length+1)) b state = walk a b state := by
  induction b generalizing a state with
  | nil => cases a <;> rfl
  | cons h t ih =>
    cases a with
    | nil => rfl
    | cons x l =>
      rw [List.length_cons,List.take_succ_cons,walk,walk,ih]

theorem walk_spec (a b : ℕ) (state : Bool) :
    (walk (binary a) (binary b) state).1 = true ↔ a<b ∨ (a=b ∧ state=true) := by
  induction b using Nat.strong_induction_on generalizing a state with
  | h b ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · rcases Nat.eq_zero_or_pos b with rfl|hb
      · simp [walk]
      rw [binary_zero,binary_pos hb,walk]
      simp [hb]
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · rw [binary_zero,binary_pos ha,walk]
      simp [ha.ne']
    rw [binary_pos ha,binary_pos hb,walk]
    rw [ih (b/2) (Nat.div_lt_self hb (by decide))]
    cases state <;> by_cases aa : a%2=1 <;> by_cases bb : b%2=1 <;>
      simp [aa,bb] <;> omega

/-- Count one right shift, a low bit extraction, the zero test and
the append, plus traversal/counting overhead. The program tape is
fixed at compile time and charged for its observed prefix only. -/
def dispatch (program : List Bool) (N : ℕ) :=
  let raw := binary N
  let e := binary (raw.length-1)
  let out := walk program e true
  (out.1, out.2 + 12*(raw.length+e.length+1))

def choose (c N : ℕ) := (dispatch (binary c) N).1
def switchFee (c N : ℕ) := (dispatch (binary c) N).2

theorem log_length (n : ℕ) : (binary n).length-1=n.log2 := by
  rw [binary_width]
  by_cases h : n=0
  · subst n;decide
  simp [h]

theorem dispatch_prefix (program : List Bool) (n : ℕ) :
    dispatch (program.take ((binary n.log2).length+1)) n = dispatch program n := by
  simp only [dispatch,log_length,walk_prefix]

theorem choose_iff (c n : ℕ) : choose c n = true ↔ c ≤ n.log2 := by
  simp [choose,dispatch,log_length,walk_spec]
  omega

theorem fee (c n : ℕ) : switchFee c n ≤ 128*(n.log2+1)^2 := by
  simp only [switchFee,dispatch,log_length,walk_fee]
  simp only [binary_width]
  have := Nat.log2_le_self n.log2
  have low : n.log2+1 ≤ (n.log2+1)^2 := le_self_pow₀ (by omega) (by decide)
  split_ifs <;> omega

/-- A finite tape for each fixed gap. Once installed, the dispatcher
only accesses the tape up to the first blank encountered on either side. -/
theorem compiled (c : ℕ) :
    ∃ tape : List Bool, tape.length ≤ c.log2+1 ∧
    ∀ n : ℕ, dispatch (tape.take ((binary n.log2).length+1)) n =
      (choose c n,switchFee c n) := by
  refine ⟨binary c,?_,fun n => ?_⟩
  · rw [binary_width]
    split <;> omega
  rw [dispatch_prefix]
  rfl

variable {U ε : ℝ} {n : ℕ}

theorem large (_hu : 1≤U) (_he : 0<ε) (_top : ε≤1) (hn : 0<n)
    (h : choose (cut U ε) n = true) : U*penalty ε/ε ≤ logb 2 n := by
  apply (Nat.le_ceil _).trans
  rw [le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2)
    ((choose_iff _ _).mp h)).trans (Nat.log2_self_le hn.ne')

theorem log_width (hn : 0<n) : logb 2 n ≤ (n.log2:ℝ)+1 := by
  rw [←Nat.cast_add_one,logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
  exact_mod_cast (Nat.lt_log2_self (n:=n)).le

theorem small (hu : 1≤U) (he : 0<ε) (top : ε≤1) (hn : 0<n)
    (h : choose (cut U ε) n = false) : logb 2 n ≤ (U+1)*penalty ε/ε := by
  have high : n.log2+1 ≤ cut U ε := by
    have notle : ¬ cut U ε ≤ n.log2 := fun he => by
      have yes := (choose_iff _ _).mpr he
      simp [h] at yes
    omega
  have upper : (n.log2:ℝ)+1 ≤ cut U ε := by exact_mod_cast high
  have hp := penalty_one he top
  have more : 1 ≤ penalty ε/ε := (le_div_iff₀ he).mpr (by linarith)
  have h₀ : 0 ≤ U*penalty ε/ε :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) he.le
  have c : (cut U ε:ℝ) < U*penalty ε/ε+1 := Nat.ceil_lt_add_one h₀
  rw [add_mul,one_mul,add_div]
  exact (log_width hn).trans (upper.trans (c.le.trans (add_le_add_right more _)))

private theorem cubic (k : ℕ) (h : 20≤k) :
    128*(k+1)^3 ≤ (2^k)^2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hi : 20 ≤ k
    · have q := Nat.pow_le_pow_left (show 2*((k+1)+1) ≤ 3*(k+1) by omega) 3
      rw [mul_pow,mul_pow] at q
      rw [pow_succ (2:ℕ) k, mul_pow]
      have e := ih hi
      omega
    have eq : k=19 := by omega
    subst k
    decide

theorem switch_bound :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, (switchFee c n:ℝ) ≤ (n:ℝ)^2 / Real.logb 2 n := by
  filter_upwards [eventually_ge_atTop (2^20 : ℕ)] with n hn
  intro c
  have nn : 1<n := by omega
  have h : 20 ≤ n.log2 := (Nat.le_log2 (show n≠0 by omega)).mpr hn
  have h' : switchFee c n * (n.log2+1) ≤ n^2 := by
    apply (Nat.mul_le_mul_right _ (fee c n)).trans
    rw [mul_assoc,←pow_succ]
    exact (cubic _ h).trans (Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _)
  rw [le_div_iff₀ (logb_pos (by norm_num) (show (1:ℝ)<n by exact_mod_cast nn))]
  exact (mul_le_mul_of_nonneg_left (log_width (n:=n) (by omega)) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast h')

end ThinMatmul.WordRAM.Uniform
