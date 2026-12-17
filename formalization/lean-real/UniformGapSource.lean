import FixedGapWidth

/-! Record the threshold of the guarded generation algorithm together
with its rate. The threshold for the logarithm of the root dimensions
is larger than the logarithm of the rate by a factor of order 1/ε. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
namespace ThinMatmul.WordRAM.FixedGap
open Real Cascade ShortListScale Compile BudgetTransfer
variable {δ : ℝ}

theorem source (hd : 0 < δ) (hs : δ ≤ 1/2) :
    ∃ (k : ℕ) (R U : ℝ), 1 ≤ R ∧ 0 ≤ U ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (s : Graded) (Y : ℝ), Y ≤ U*penalty ε/ε ∧ s.Covers k δ ε Y ∧
        ((1+2*s.rate:ℕ):ℝ) ≤ (2:ℝ)^(R*penalty ε) := by
  obtain ⟨k,F,A₀,C,D,cp,large⟩ := Guarded.uniform_search hd hs (L:=184921) le_rfl
  obtain ⟨N,build⟩ := Filter.eventually_atTop.mp large
  let A := max (A₀+42) (1+3*C)
  have ha : 1 ≤ A := (show 1 ≤ 1+3*C by linarith).trans (le_max_right _ _)
  let J := max 513 N
  let B := A+J+1
  have hb : 1 ≤ B := by unfold B;linarith [Nat.cast_nonneg (α:=ℝ) J]
  have ap0 : 0 ≤ A := zero_le_one.trans ha
  let R := 3 + A * shapeCost B
  have rp : 1 ≤ R := by unfold R;linarith [mul_nonneg ap0 (shapeCost_pos hb)]
  let U := 3*B*shapeCost B
  have up : 0 ≤ U := mul_nonneg (by linarith) (shapeCost_pos hb)
  refine ⟨k,R,U,rp,up,?_⟩
  intro ε he hu
  let n := ⌈(A+J)/ε⌉₊
  have cut₀ : (A+J)/ε ≤ n := Nat.le_ceil _
  have low : J ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact le_trans ((le_div_iff₀ he).mpr (by
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) J) hu])) cut₀
  have high : (n:ℝ) ≤ B/ε := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A+J)/ε)).le.trans
    rw [show B=A+J+1 from rfl,add_div (A+J) 1]
    exact add_le_add_right (show 1 ≤ 1/ε from (le_div_iff₀ he).mpr (by linarith)) _
  have ample : A ≤ ε*n := by
    rw [mul_comm]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg J)).trans ((div_le_iff₀ he).mp cut₀)
  have sc := penalty_bound ((le_max_left 513 N).trans low) he hu hb high
  have hn : 0 < n := by unfold J at low;omega
  let H := factor A (Φ n)
  let m := ⌈1+H⌉₊
  obtain ⟨T,guard,origin,_,_,build⟩ := build n ((le_max_right 513 N).trans low)
  have start : 3*(n:ℝ)*Φ n ≤ U*penalty ε/ε := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ) ≤ 3))
      sc (by positivity) (by have : 0 < B := (by linarith); positivity)) ?_
    unfold U
    exact le_of_eq (by ring)
  refine ⟨⟨T,m,F,guard,origin⟩,3*(n:ℝ)*Φ n,start,?_,?_⟩
  case refine_2 =>
    have hp : 1 ≤ H := one_le_rpow (by norm_num) (by positivity)
    have hm : (m:ℝ) ≤ 1+H+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 1+H)).le
    have price : 3 + A*(Φ n:ℝ) ≤ R*penalty ε := by
      unfold R
      rw [add_mul,mul_assoc A]
      exact add_le_add (by linarith [penalty_one he hu])
        (mul_le_mul_of_nonneg_left sc ap0)
    apply le_trans _ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) price)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    change ((1+2*m:ℕ):ℝ) ≤ _
    norm_num
    unfold H factor at hp hm
    linarith
  intro a b c ap bp hp ρ x lo hi xp huge ea ec fit
  obtain ⟨upper,yes⟩ := build ρ x lo hi huge
  let q := SharpBoundary.quotient (184921:ℕ) D n x
  have ample : 1+3*C ≤ ε*n := (le_max_right _ _).trans ample
  have margin : (1+3*C)*q ≤ ε*x := by
    have eq := mul_le_mul_of_nonneg_left upper (by linarith : 0 ≤ 1+3*C)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<n)] at eq
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n)
    unfold q
    linarith only [eq,mul_le_mul_of_nonneg_right ample xp]
  have le : lg b ≤ κ ρ*x := fit.trans (mul_le_mul_of_nonneg_right (by linarith) xp)
  have ba := (lg_le bp ap).mp (by
    rw [← ea]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg (1-ρ)]) xp))
  have bc := (lg_le bp hp).mp (by
    rw [← ec]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg ρ]) xp))
  have width : (b:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) := by
    rw [← recover bp]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [margin,fit])
  have row : rows ρ x = a := by rw [rows,side,ea,recover ap,Nat.ceil_natCast]
  have col : cols ρ x = c := by rw [cols,side,ec,recover hp,Nat.ceil_natCast]
  have size := vol_le ρ x
  change vol x ≤ (rows ρ x:ℝ)*cols ρ x at size
  rw [row,col] at size
  have positiveH : 0 ≤ H := by unfold H factor;positivity
  have more : factor (A₀+42) (Φ n) ≤ H := by
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have top : vol x*(1+H) ≤ ((m*(a*c):ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm (m:ℝ)]
    exact mul_le_mul size (Nat.le_ceil _) (by positivity) (by positivity)
  have sv : savingFactor n q ≤ 1 := (discount_bound (M:=0) (q:=q) hn).2
  have work : vol x * factor (A₀+42) (Φ n) ≤ ((m*(a*c):ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith : factor (A₀+42) (Φ n) ≤ 1+H)
      (by unfold vol; positivity : 0 ≤ vol x)).trans top
  have hit := yes b (m*(a*c)) (m*(a*c)) width work
    ((mul_le_mul_of_nonneg_left (add_le_add_right ((mul_le_of_le_one_right (show 0 ≤ factor (A₀+42) (Φ n) by unfold factor;positivity) sv).trans more) _)
      (by unfold vol;positivity : 0 ≤ vol x)).trans top)
  dsimp only at hit
  rw [row,col] at hit
  obtain ⟨p,e,_,fee⟩ := hit
  rw [origin.same] at e
  exact ⟨⟨_,p.val.plan,p.property.1⟩,congrArg (Option.map (fun w : Answer a c 3 b
      (m*(a*c)) (m*(a*c)) => (⟨_,w.val.plan,w.property.1⟩ : Offer a b c))) e,⟨ba,bc,p.property.2.1⟩,fee⟩

end ThinMatmul.WordRAM.FixedGap
