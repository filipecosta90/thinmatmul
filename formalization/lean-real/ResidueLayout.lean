import ResidueLayoutIO

/-! Coefficient layout for the square outer dimensions.
The conversion allowance counts the r visits per entry, with 32
word operations per visit for indexing, shifts, masks, reads and writes.
The field and its packing width may vary at every call. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.WordRAM.ResidueLayout
open Filter Real PackedRam

def visits (N e r : ℕ) := (N*e + e*N + N*N)*r
def clock (N e r L : ℕ) := L + 32*visits N e r
noncomputable def multiplier (X K : ℝ) := max K 0 * X + 96

theorem account {N e r L p : ℕ} {X K : ℝ} (hn : 2 ≤ N) (he : e ≤ N)
    (hp : 2 ≤ p) (hr : 0 < r) (hx : 0 ≤ X) (fit : ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X)
    (paid : (L:ℝ) ≤ K*((N:ℝ)*N*logb 2 ((p^r:ℕ):ℝ)/logb 2 N)) :
    (clock N e r L:ℝ) ≤ multiplier X K * (N:ℝ)^2 * r ∧
    multiplier X K * (N:ℝ)^2 * r ≤ multiplier X K * X * (N:ℝ)^2 * logb 2 N := by
  have n1 : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have np : 0 < (N:ℝ) := by linarith
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have qp : 1 ≤ ((p^r:ℕ):ℝ) := by push_cast;exact one_le_pow₀ (by linarith)
  have lp := logb_pos (show (1:ℝ)<2 by norm_num) n1
  have lq := logb_nonneg (show (1:ℝ)<2 by norm_num) qp
  have upper := logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) (by linarith) fit
  rw [logb_rpow_eq_mul_logb_of_pos np] at upper
  have lr : (r:ℝ) ≤ X * logb 2 N := by
    apply le_trans _ upper
    rw [Nat.cast_pow,Real.logb_pow]
    apply le_mul_of_one_le_right (by positivity)
    exact (show (1:ℝ) = logb 2 2 by norm_num [Real.logb, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']).le.trans
      (logb_le_logb_of_le (by norm_num) (by norm_num) p2)
  have base : (L:ℝ) ≤ max K 0 * X * (N:ℝ)^2 := by
    refine (paid.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))).trans ?_
    rw [show max K 0 * X * (N:ℝ)^2 = max K 0 * ((N:ℝ)^2*X) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_right ..)
    rw [div_le_iff₀ lp]
    linarith only [mul_le_mul_of_nonneg_left upper (sq_nonneg (N:ℝ))]
  have slots : visits N e r ≤ 3*(N*N)*r := by
    unfold visits
    apply Nat.mul_le_mul_right
    have a := Nat.mul_le_mul_left N he
    have b := Nat.mul_le_mul_right N he
    omega
  have en : (visits N e r:ℝ) ≤ 3*((N:ℝ)*N)*r := by exact_mod_cast slots
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have pm : 0 ≤ multiplier X K := by unfold multiplier; positivity
  constructor
  · have u := base.trans (le_mul_of_one_le_right (by positivity) r1)
    rw [clock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold multiplier
    linarith only [en,u]
  · linarith only [mul_le_mul_of_nonneg_left lr (show 0 ≤ multiplier X K*(N:ℝ)^2 by positivity)]

theorem coefficient_time {β X : ℝ} (low : 0 ≤ β) (gap : β < 1/2) (hx : 0 ≤ X) :
    ∃ (src : Supplier) (D t C w : ℕ) (U : ℝ), 0 < t ∧ src.Registered ∧ 0 ≤ U ∧
      ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^β →
      let h := measured N N
      ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio 1) C h N N L w ∧
          (clock N e r L:ℝ) ≤ U*(N:ℝ)^2*r ∧
          U*(N:ℝ)^2*r ≤ U*X*(N:ℝ)^2*logb 2 N ∧
          (let gen := src.middle.backend;
            Correct gen.issue p r (2^(w*h)) h C D t N e N ∧
            PolynomialRun gen.issue hp r (2^(w*h)) h C D t N e N 1 L ∧
            gen.Paid (Monic.digits_valid hp r) (2^(w*h)) h C D t N e N src.data.bill
              (Monic.prepare r) L) := by
  obtain ⟨src,D,t,ht,ok,runs⟩ := both_charged low gap
  obtain ⟨C,w,_,_,_,K,h⟩ := (runs X hx).1
  refine ⟨src,D,t,C,w,multiplier X K,ht,ok,by unfold multiplier;positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with N time hn
  intro e he bound _h p r hp hr fit
  have run := (time e he bound).1 p r hp hr fit
  simp only [rpow_one,Nat.ceil_natCast] at run
  obtain ⟨L,space,paid,good,charged⟩ := run
  have ne : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have small : (e:ℝ) ≤ N := bound.trans ((rpow_le_rpow_of_exponent_le ne
    (show β ≤ 1 by linarith)).trans_eq (rpow_one _))
  have a := account hn (Nat.cast_le.mp small) hp hr hx fit paid
  exact ⟨L,space,a.1,a.2,correct good,good,charged⟩

end ThinMatmul.WordRAM.ResidueLayout
