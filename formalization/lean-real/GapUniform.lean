import GapCosts

/-! A single tilt covers the residual widths when the chosen scale
is limited by the input size. No replication estimate is needed. -/
namespace ThinMatmul.Cascade
open Real BudgetTransfer ShortListScale
noncomputable section
variable {ε x ρ A B E K Y δ : ℝ} {n q c M : ℕ}

def widening (A : ℝ) (M : ℕ) := 24 + A*(1+6*M)

theorem widened (ha : 1 ≤ A) (he : 0 < ε) (hx : 0 ≤ x) (hn : 0 < n)
    (hm : M^2 ≤ n) (pay : A ≤ 2*κ ρ*M)
    (small : (q:ℝ) ≤ 6*Y) (bits : (Φ n:ℝ) ≤ Y) (room : widening A M * Y ≤ E)
    (hs : 0 ≤ ε^3/K*x) (save : ε^3/K*x ≤ (q:ℝ)/n^2)
    {P : Rect ρ x c} (pos : 0 < c) (ok : P.Correct)
    (cost : Cost P (wideFactor n q M A) (discount n q M))
    (gain : κ ρ*x+2*κ ρ*M*q - A*q ≤ logb 2 (c:ℝ)) : Below ρ x ε K E := by
  have wide : (κ ρ-ε)*x ≤ logb 2 (c:ℝ) := by
    linarith only [gain,mul_le_mul_of_nonneg_right pay (Nat.cast_nonneg (α:=ℝ) q),mul_nonneg he.le hx]
  apply from_work ok (crop_columns pos wide) cost.work hs
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have g : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have left : 2*(M:ℝ)^2*q/n ≤ 2*q := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) q)]
  have right := (div_le_self (by positivity : 0 ≤ (M:ℝ)*q) np).trans
    (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  have sv := save.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ np))
  apply le_trans _ room
  unfold widening
  linarith only [left,sv,small,mul_le_mul_of_nonneg_left (add_le_add bits right)
    (zero_le_one.trans ha),show 0 ≤ Y from (Nat.cast_nonneg _).trans bits]

theorem selected_cost (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (he : 0 < ε) (hu : ε ≤ 1) (hx : 0 ≤ x) (ha : 1 ≤ A)
    (hb : 1 ≤ B) (hn : 513 ≤ n) (hm : M^2 ≤ n) (pay : A ≤ 4*δ^2*M)
    (maxn : (n:ℝ) ≤ B/ε) (test : A ≤ ε*n ∨ ((n:ℝ)+1 ≤ B/ε ∧ x < 3*((n:ℝ)+1)*Φ (n+1)))
    (low : x/(2*n) ≤ q) (high : (q:ℝ) ≤ x/n)
    (build : ∀ t : ℕ, t^2 ≤ n → ∃ c : ℕ, 0 < c ∧ ∃ P : Rect ρ x c, P.Correct ∧
      Cost P (wideFactor n q t A) (discount n q t) ∧
      κ ρ*x + 2*κ ρ*t*q - A*q ≤ logb 2 c)
    (price : widening A M * (shapeCost B * penalty ε) ≤ E) :
    Below ρ x ε (savingDen B) E := by
  have bp : 0 < B := by linarith
  have pos : 0 < n := by omega
  have sc := penalty_bound hn he hu hb maxn
  have save := savings he hb hx pos maxn low
  rcases test with good|⟨next,top⟩
  · obtain ⟨c,hc,P,ok,cost,wide⟩ := build 0 (by simp)
    refine margin_cost ha hx pos high good (le_trans ?_ price) save hc ok cost wide
    apply mul_le_mul _ sc (Nat.cast_nonneg _) _
    · unfold widening
      linarith [mul_nonneg (zero_le_one.trans ha) (Nat.cast_nonneg (α:=ℝ) M)]
    · unfold widening
      have := zero_le_one.trans ha
      positivity
  · obtain ⟨c,hc,P,ok,cost,wide⟩ := build M hm
    have width : A ≤ 2*κ ρ*M := by
      apply pay.trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold κ
      nlinarith [mul_le_mul lo (show δ ≤ 1-ρ by linarith) hd.le (hd.le.trans lo)]
    have count : (q:ℝ) ≤ 6*(Φ (n+1):ℝ) := by
      apply high.trans
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
      have np : (1:ℝ) ≤ n := by exact_mod_cast pos
      linarith only [top,mul_le_mul_of_nonneg_right np (Nat.cast_nonneg (α:=ℝ) (Φ (n+1)))]
    have near := penalty_bound (show 513 ≤ n+1 by omega) he hu hb (by push_cast; exact next)
    have hs : 0 ≤ ε^3/savingDen B*x := by unfold savingDen; positivity
    exact widened ha he hx pos hm width (count.trans (mul_le_mul_of_nonneg_left near
      (by norm_num))) sc price hs save hc ok cost wide

theorem Transfer.below_log {L : ℕ} (transfer : Transfer δ L) (hd : 0 < δ) :
    ∃ R K : ℝ, 1 ≤ R ∧ 1 ≤ K ∧ ∀ ρ ε x : ℝ, δ ≤ ρ → ρ ≤ 1-δ →
      0 < ε → ε ≤ κ ρ → 0 ≤ x → Below ρ x ε K (R * penalty ε) := by
  obtain ⟨A,D,ha,_,N,make⟩ := transfer
  obtain ⟨M,pay⟩ := exists_nat_ge (A/(4*δ^2))
  have charge : A ≤ 4*δ^2*M := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 4*δ^2)).mp pay
  let j := max 513 (max N (M^2))
  have hj : 513 ≤ j := le_max_left ..
  have start : N ≤ j := le_trans (le_max_left ..) (le_max_right ..)
  have hw : M^2 ≤ j := le_trans (le_max_right ..) (le_max_right ..)
  let B := A+j+1
  have hb : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) j]
  let Y := 3*(j:ℝ)*Φ j
  let R := max (3+2*Y) (widening A M * shapeCost B)
  have yp : 0 ≤ Y := by unfold Y; positivity
  have rp : 3+2*Y ≤ R := le_max_left ..
  have den : 1 ≤ savingDen B := by
    unfold savingDen
    linarith [one_le_pow₀ (n:=3) hb]
  refine ⟨R,savingDen B,by linarith,den,?_⟩
  intro ρ ε x lo hi he hk hx
  have hu : ε ≤ 1 := hk.trans (by unfold κ; nlinarith [sq_nonneg (ρ-1/2)])
  rcases le_or_gt Y x with big|tiny
  · obtain ⟨n,ge,large,size,test⟩ := selection hj ha he hu big
    obtain ⟨_,low,high,all⟩ := make n (start.trans ge) ρ x lo hi large
    apply selected_cost hd lo hi he hu hx ha hb (hj.trans ge) (hw.trans ge) charge
      size test low high all
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans (penalty_one he hu))
  · have dp := zero_lt_one.trans_le den
    apply small_direct (hd.le.trans lo) (by linarith) he hx (by positivity)
    have e : ε^3 ≤ 1 := pow_le_one₀ he.le hu
    have v := mul_le_mul_of_nonneg_right ((div_le_self (pow_nonneg he.le 3) den).trans e) hx
    exact le_trans (by linarith only [v,tiny,rp] : 3+x+ε^3/savingDen B*x ≤ R)
      (le_mul_of_one_le_right (by linarith) (penalty_one he hu))

end
end ThinMatmul.Cascade
