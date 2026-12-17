import IntegerChoiceThin
import TiltChoice

/-! The actual three-run thin witness for rational weights, with the
closing dimensions and all per-axis loan conditions. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open Real SingleRun RunLoans BudgetTransfer
open Population (r ell)
open ShortListScale (Φ)
variable {n d K M : ℕ} {ρ : ℝ}

def policy (u v n M : ℕ) : Adaptive :=
  ⟨fun t => if M^2 ≤ t then M else 0,fun t => by split <;> simp_all,binary u v n⟩

private theorem room (h₀ : 0 < ρ) (h₁ : ρ < 1) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : ℕ, M^2 ≤ n →
      2*(M:ℝ)+2*K ≤ min (ρ^2) ((1-ρ)^2)*n := by
  let A := min (ρ^2) ((1-ρ)^2)
  have pos : 0 < A := lt_min (by positivity) (pow_pos (sub_pos.mpr h₁) 2)
  obtain ⟨T,t⟩ := exists_nat_ge ((2+2*(K:ℝ))/A)
  have b := (div_le_iff₀ pos).mp t
  have one : 1 ≤ T := Nat.pos_of_ne_zero fun hz => by
    rw [hz,Nat.cast_zero,zero_mul] at b
    linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨T^2,fun n hn M hm => ?_⟩
  have lt : (1:ℝ) ≤ max (T:ℝ) M := le_trans (by exact_mod_cast one) (le_max_left _ _)
  have sq : max (T:ℝ) M * T ≤ (n:ℝ) := by
    have r : max T M * T ≤ n := by
      rcases le_total M T with v|v
      · rw [max_eq_left v,← pow_two]; exact hn
      · rw [max_eq_right v]
        exact (Nat.mul_le_mul_left _ v).trans (by simpa only [pow_two] using hm)
    exact_mod_cast r
  calc
    _ ≤ max (T:ℝ) M * (2 + 2*(K:ℝ)) := by
      nlinarith [le_max_right (T:ℝ) (M:ℝ),Nat.cast_nonneg (α:=ℝ) K]
    _ ≤ max (T:ℝ) M * (T*A) := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ A*n := by rw [← mul_assoc,mul_comm _ A]; exact mul_le_mul_of_nonneg_left sq pos.le

/-- One orientation for all depths, arbitrary M up to √n. -/
theorem thin_witness {δ : ℝ} (hp : 0 < δ) (hh : δ ≤ 1/2) (hk : 184921 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u v : ℕ, 0 < v → u ≤ v →
      let ρ := (u:ℝ)/v
      δ ≤ ρ → ρ ≤ 1-δ → ∀ hn : 513 ≤ n, ∀ M : ℕ, M^2 ≤ n →
      let z := policy u v n M
      z.M n = M ∧ ∀ d, Φ n ≤ d → d ≤ n^5 →
        let a := Adaptive.traces hn d z
        CoreResult K a ∧ DimensionsAt ρ K a ∧
        (∀ i, (plans a i).financed 29 K n d) ∧
        final K a 0 ≤ min (final K a 1) (final K a 2) ∧
        ∀ l ps, l++ps = ActualGains.pairs n → ∀ i,
          ((run [false,true] false v (weights u v) ps).num i).natAbs ≤ 2*v*2^(3*d) := by
  have lt : δ < 1 := by linarith
  obtain ⟨D,base⟩ := aspect hp lt
  obtain ⟨N,tiny⟩ := eventual_loan D 29
  obtain ⟨N',small⟩ := room hp lt K
  refine ⟨max N N',?_⟩
  intro n big u v hv hu ρ lo hi hn M hm z
  have h₀ : 0 < ρ := hp.trans_le lo
  have h₁ : ρ < 1 := by linarith
  have rates (n M : ℕ) (i : Fin 3) : 1 ≤ D*TiltGains.rate ρ n M i := by
    have e := base 1 0 0
    norm_num [TiltGains.rate] at e
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have cmp : δ*(1-δ) ≤ ρ*(1-ρ) := by nlinarith
    apply cmp.trans
    unfold TiltGains.rate
    split
    · rw [mul_assoc (1 + _)]
      exact le_mul_of_one_le_left (mul_nonneg h₀.le (by linarith)) (le_add_of_nonneg_right (by positivity))
    · split
      · exact mul_le_of_le_one_left (by linarith) h₁.le
      · exact mul_le_of_le_one_right h₀.le (by linarith)
  have side : min (δ^2) ((1-δ)^2) ≤ min (ρ^2) ((1-ρ)^2) := by
    apply (min_le_left _ _).trans
    apply le_min <;> nlinarith
  have ge : 257 ≤ n := by omega
  have ok := thin_trace hv hu ge (z.hm n)
  let _ : Fact ((z.M n)^2 ≤ n) := ⟨z.hm n⟩
  refine ⟨by simp [z,policy,hm],?_⟩
  intro d hd upper
  let a := Adaptive.traces hn d z
  have hd' : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have balanced : TiltGains.Balanced ρ a.a ∧ TiltGains.Balanced ρ a.b ∧
      TiltGains.Balanced ρ a.c :=
    ⟨ok _ (firstRanks _),ok _ (firstRanks _),ok _ (firstRanks _)⟩
  obtain ⟨res,dims,fs⟩ := finance a ge hd' (fund_plans a ge hd' upper balanced)
    (tiny n (by omega)) hk (rates _ _)
  exact ⟨res,dims,fs,dims.fits h₀ h₁ (by omega) ((small n (by omega) _ (z.hm n)).trans
    (mul_le_mul_of_nonneg_right side (Nat.cast_nonneg n))),fun _ _ e => thin_bits hv hu (by omega) hd' e⟩

end ThinMatmul.IntegerChoice
