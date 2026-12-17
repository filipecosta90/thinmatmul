import RefreshPoint
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}

theorem mode (hp : 0 ≤ p) (up : p ≤ 1) (m : ℕ) :
    ∃ a ≤ m, |(a:ℝ)-m*p| ≤ 1 ∧
      ∀ f : ℕ → ℝ, (∀ i ≤ m, 0 ≤ f i) →
        f a ≤ (2*((m:ℝ)+1))*trials p m f := by
  by_cases e : p ≤ 1/2
  · exact left hp e m
  obtain ⟨a,h,d,g⟩ := left (sub_nonneg.mpr up) (by linarith : 1-p ≤ 1/2) m
  refine ⟨m-a,by omega,?_,?_⟩
  · rw [Nat.cast_sub h,abs_le]
    constructor <;> linarith [abs_le.mp d]
  · intro f non
    rw [trials_rev hp up]
    exact g (fun i => f (m-i)) (fun i _ => non (m-i) (Nat.sub_le ..))

def draws (z : Fin 3 → ℝ) : ℕ → (List (Fin 3) → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => ∑ i, z i * draws z n (fun w => F (i::w))

variable {Z : Fin 3 → ℝ}

theorem draws_mono {F G : List (Fin 3) → ℝ} (hz : Valid Z)
    (h : ∀ w, w.length=n → F w ≤ G w) : draws Z n F ≤ draws Z n G := by
  induction n generalizing F G with
  | zero => exact h _ rfl
  | succ n ih =>
    rw [draws,draws]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih fun w p => h _ (by simp [p])) (hz.1 _)

theorem draws_mul (Z : Fin 3 → ℝ) (n : ℕ) (x : ℝ) (f : List (Fin 3) → ℝ) :
    draws Z n (fun i => x*f i) = x*draws Z n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draws,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (fun w => f (i::w))]
    ring

theorem splitDraws (hp : 0 ≤ p) (up : p ≤ 1)
    (e₀ : Z 0 = p) (e₁ : Z 1 = (1-p)*q) (e₂ : Z 2 = (1-p)*(1-q))
    (m : ℕ) (F : ℕ → ℕ → ℝ) :
    draws Z m (fun w => F (w.count 0) (w.count 1)) =
      trials p m (fun a => trials q (m-a) (F a)) := by
  induction m generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [draws,Fin.sum_univ_three,e₀,e₁,e₂]
    have r₀ := ih (fun a b => F (a+1) b)
    have r₁ := ih (fun a b => F a (b+1))
    simp only [List.count_cons]
    norm_num
    rw [r₀,r₁,ih F]
    have u : trials p n (fun a => trials q (n+1-a) (F a)) =
        trials p n (fun a => q*trials q (n-a) (fun b => F a (b+1))+
          (1-q)*trials q (n-a) (F a)) := by
      apply le_antisymm <;> apply trials_mono hp up <;> intro i l <;>
        rw [show n+1-i=n-i+1 by omega,trials]
    simp only [trials,Nat.succ_sub_succ_eq_sub]
    rw [u,trials_add,trials_mul,trials_mul]
    ring

end
end ThinMatmul.Border.Refresh
