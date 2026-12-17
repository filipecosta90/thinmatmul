import TiltReceipts

/-! Existence of compatible integer receipts and size estimates on one clock.
For fixed aspect ratio the gap between the width and each long side absorbs
both the tilt and all additive losses, uniformly over the permitted M. -/
namespace ThinMatmul.RunLoans
open Real SingleRun BudgetTransfer
open Population (r ell)
open ShortListScale (Φ)
noncomputable section
variable {n d K M : ℕ} {ρ : ℝ}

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

theorem DimensionsAt.fits {a : Three n d M} (h : DimensionsAt ρ K a)
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (hn : 0 < n)
    (small : 2*(M:ℝ)+2*K ≤ min (ρ^2) ((1-ρ)^2)*n) :
    final K a 0 ≤ min (final K a 1) (final K a 2) := by
  have side (i : Fin 3) (b : TiltGains.rate ρ n M 0*n + 2*K ≤ TiltGains.rate ρ n M i*n) :
      final K a 0 ≤ final K a i := by
    have kp := h.pos 0
    have xp := h.pos i
    have c : (final K a 0:ℝ) ≤ final K a i := by
      apply (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mp
      linarith only [(abs_le.mp (h.estimate 0)).2,(abs_le.mp (h.estimate i)).1,
        mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) d)]
    exact_mod_cast c
  have e : TiltGains.rate ρ n M 0*n = ρ*(1-ρ)*n + 2*M*(ρ*(1-ρ)) := by
    norm_num [TiltGains.rate]
    field_simp
  have u : 2*(M:ℝ)*(ρ*(1-ρ)) ≤ 2*M := by
    apply mul_le_of_le_one_right (by positivity)
    exact (mul_le_of_le_one_right h₀.le (by linarith : 1-ρ ≤ 1)).trans h₁.le
  apply le_min
  · apply side
    rw [e]
    norm_num [TiltGains.rate]
    linarith only [u,small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))]
  · apply side
    rw [e]
    norm_num [TiltGains.rate]
    linarith only [u,small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))]

/-- One orientation for all depths, arbitrary M up to √n. -/
theorem choose_traces {δ : ℝ} (hp : 0 < δ) (hh : δ ≤ 1/2) (hk : 184921 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ → ∀ hn : 513 ≤ n, ∀ M : ℕ, M^2 ≤ n →
      ∃ z : Adaptive, z.M n = M ∧ ∀ d, Φ n ≤ d → d ≤ n^5 →
        let a := Adaptive.traces hn d z
        CoreResult K a ∧ DimensionsAt ρ K a ∧
        (∀ i, (plans a i).financed 29 K n d) ∧
        final K a 0 ≤ min (final K a 1) (final K a 2) := by
  have lt : δ < 1 := by linarith
  obtain ⟨D,base⟩ := aspect hp lt
  obtain ⟨N,tiny⟩ := eventual_loan D 29
  obtain ⟨N',small⟩ := room hp lt K
  refine ⟨max N N',fun n big ρ lo hi hn M hm => ?_⟩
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
  let f := fun t : ℕ => if n = t then M else 0
  have bound (t : ℕ) : (f t)^2 ≤ t := by
    unfold f
    split
    · subst t; exact hm
    · simp
  have ge : 257 ≤ n := by omega
  obtain ⟨w,ok⟩ := TiltGains.scored ge (bound n) h₀.le h₁.le
  let z : Adaptive := ⟨f,bound,w⟩
  let _ : Fact ((z.M n)^2 ≤ n) := ⟨bound n⟩
  refine ⟨z,show f n = M by simp [f],?_⟩
  intro d hd hu
  let a := Adaptive.traces hn d z
  have hd' : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have balanced : TiltGains.Balanced ρ a.a ∧ TiltGains.Balanced ρ a.b ∧
      TiltGains.Balanced ρ a.c :=
    ⟨ok _ (firstRanks _),ok _ (firstRanks _),ok _ (firstRanks _)⟩
  obtain ⟨res,dims,fs⟩ := finance a ge hd' (fund_plans a ge hd' hu balanced)
    (tiny n (by omega)) hk (rates _ _)
  exact ⟨res,dims,fs,dims.fits h₀ h₁ (by omega) ((small n (by omega) _ (z.hm n)).trans
    (mul_le_mul_of_nonneg_right side (Nat.cast_nonneg n)))⟩

end
end ThinMatmul.RunLoans
