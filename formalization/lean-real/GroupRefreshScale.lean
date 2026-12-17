import GroupRefreshAll

/-! Numerical room in the discretization of the occupation clock. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {r N k n m ℓ : ℕ} {t : ℝ}

theorem fine_enough (hl : 100≤ℓ) (hN : N=2^ℓ) (hk : k=16*N) (hr : r=N^100) :
    2*k^2 ≤ r := by
  rw [hr,hk,hN,← pow_mul,show (16:ℕ) = 2^4 by decide,← pow_add,
      ← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mark_span (a : 0≤t) (b : t≤1/2) : -log (1-t) ≤ 2*t := by
  have hp : 0<1-t := by linarith
  have bound := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,← one_div] at bound
  have inv : 1/(1-t) ≤ 1+2*t := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

theorem span_unit {ts : List ℝ} (kr : 2*k^2 ≤ r) (kp : 0<k) (q : StepRange r ts)
    (t : ℝ) (ht : t∈ts) : -log (1-t) ≤ (1/(k:ℝ))^2 := by
  have two : 2 ≤ r := le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos kp)) kr
  obtain ⟨a,b⟩ := q.ready two _ ht
  have rp : 0<r := by omega
  have g := (mark_span a b).trans (mul_le_mul_of_nonneg_left (q t ht).2
    (by norm_num : 0≤(2:ℝ)))
  refine g.trans ?_
  have e : (2:ℝ)*k^2 ≤ r := by exact_mod_cast kr
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem fee_bits (hl : 100≤ℓ) (hN : N=2^ℓ) (hk : k=16*N) (ha : m≤N) :
    (2*((m:ℕ)+1))^2*(4*k^3)^3*2 ≤ 2^(16*ℓ) := by
  have p : 0<N := by rw [hN];positivity
  have a : 2*(m+1) ≤ 2^(2+ℓ) := by rw [pow_add,← hN];omega
  have b : 4*k^3 = 2^(2+(4+ℓ)*3) := by
    rw [hk,hN,show (16:ℕ) = 2^4 by decide,← pow_add,← pow_mul,pow_add 2 2]
    rw [show (2:ℕ)^2=4 by decide]
  rw [b]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a 2))).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fee_room (hl : 100≤ℓ) (hN : N=2^ℓ) (hk : k=16*N) (ha : m≤N) :
    (2:ℝ)^(-(16*(ℓ:ℝ))) * (2*((m:ℝ)+1))^2 * (4*(k:ℝ)^3)^3 ≤ 1/2 := by
  have a : (2:ℝ)^(16*(ℓ:ℝ)) = (2:ℝ)^(16*ℓ) := by
    rw [← rpow_natCast];push_cast;rfl
  rw [rpow_neg (by norm_num : (0:ℝ)≤2),a,mul_assoc,inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
  exact_mod_cast fee_bits hl hN hk ha

theorem minute_count (hl : 100≤ℓ) (hN : N=2^ℓ) (hk : k=16*N)
    (hn : ℓ^2 ≤ n) (upper : n≤N) :
    ∃ m : ℕ, 0 < m ∧ m ≤ N ∧
      (k*m:ℝ)*(1/k+(1/k)^2) ≤ n*log 2 ∧ n*log 2 ≤ (k*m:ℝ)*(1/k)+3 := by
  have e : 10000 ≤ n := (Nat.pow_le_pow_left hl 2).trans hn
  have e' : (10000:ℝ) ≤ n := by exact_mod_cast e
  have lb : (2:ℝ) ≤ n*log 2 := by nlinarith [log_two_window.1]
  let u := ⌊(n:ℝ)*log 2⌋₊
  have high : (u:ℝ) ≤ n*log 2 := Nat.floor_le (by linarith)
  have low : (n:ℝ)*log 2 < u+1 := Nat.lt_floor_add_one _
  have uge : 2 ≤ u := by
    by_contra! c
    linarith [show (u:ℝ)≤1 by exact_mod_cast (show u≤1 by omega)]
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast upper
  have uN : u ≤ N := by exact_mod_cast
    (high.trans ((mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n)
      log_two_window.2).trans hn'))
  let m := u-1
  have hm : m+1=u := by unfold m;omega
  have e : (m:ℝ)+1=u := by exact_mod_cast hm
  have kp : 0<k := by omega
  have mq : (m:ℝ)/k≤1 :=
    (div_le_one (by positivity : (0:ℝ)<k)).mpr (by exact_mod_cast (show m≤k by omega))
  refine ⟨m,by omega,by omega,?_,?_⟩
  · rw [show (k*m:ℝ)*(1/k+(1/k)^2) = m+(m:ℝ)/k by field_simp]
    linarith
  rw [show (k*m:ℝ)*(1/k) = (m:ℝ) by field_simp]
  linarith

end ThinMatmul.Border.Refresh
