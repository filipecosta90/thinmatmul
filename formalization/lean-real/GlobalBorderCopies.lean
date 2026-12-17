import BorderPairBudget
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.Border.Paired
noncomputable section
variable {n F H B r I q : ℕ} {τ δ : ℝ} {L U : Gains} {jobs : Tail.Jobs} {g : Chunks}

theorem Setup.height (a : Setup n F H B r I q τ δ L U jobs g) : F ≤ H :=
  Nat.le_of_dvd (by have := a.cap; omega) a.divide

theorem Setup.copies (a : Setup n F H B r I q τ δ L U jobs g)
    {t : ℕ} (dt : t ≤ q) {N : ℕ} (cost : (I:ℝ)*survival F τ^t ≤ N) :
    Grid.room F H N := by
  obtain ⟨lo,hi⟩ := Grid.range a.fine
  have hF : 1 ≤ (F:ℝ) := by exact_mod_cast (show 1 ≤ F by have := a.fine;omega)
  have l : 0 ≤ 1-Grid.loss F := by linarith
  have pos := a.tau
  have p : 0 ≤ survival F τ := by unfold survival;positivity
  have u : survival F τ ≤ 1 := by
    unfold survival
    apply (div_le_one (by positivity)).mpr
    have p₁ : (1-Grid.loss F)^7 ≤ 1 := pow_le_one₀ l (by linarith)
    exact (mul_le_mul p₁ a.small pos zero_le_one).trans (by rw [one_mul];exact one_le_pow₀ hF)
  have e := a.quantity.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p u dt) (Nat.cast_nonneg I)).trans cost)
  unfold Grid.room
  exact_mod_cast e
end
end ThinMatmul.Border.Paired
namespace ThinMatmul.Border.Global
end ThinMatmul.Border.Global
