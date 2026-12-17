import RefreshSuccess
import TiltBinomial
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}

def trials (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, F => F 0
  | n+1, F => p*trials p n (fun k => F (k+1))+(1-p)*trials p n F

theorem trials_mono {f g : ℕ → ℝ} (hp : 0 ≤ p) (pp : p ≤ 1)
    (h : ∀ k ≤ n, f k ≤ g k) : trials p n f ≤ trials p n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [trials,trials]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun k v => h _ (by omega))) hp)
      (mul_le_mul_of_nonneg_left (ih (fun k v => h _ (by omega))) (sub_nonneg.mpr pp))

theorem trials_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    trials p n (fun i => f i + g i) = trials p n f + trials p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [trials]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)),ih f g]
    ring

theorem trials_mul (p : ℝ) (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    trials p n (fun i => x*f i) = x*trials p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [trials]
    rw [ih (fun i => f (i+1)),ih f]
    ring

theorem trials_const (p : ℝ) (n : ℕ) (x : ℝ) : trials p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trials,ih]
    ring

theorem trials_rev (hp : 0 ≤ p) (pp : p ≤ 1) (n : ℕ) (f : ℕ → ℝ) :
    trials p n f = trials (1-p) n (fun i => f (n-i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [trials]
    rw [ih f,ih (fun i => f (i+1))]
    simp only [Nat.succ_sub_succ_eq_sub,sub_sub_cancel]
    have eq : trials (1-p) n (fun i => f (n+1-i)) =
        trials (1-p) n (fun i => f (n-i+1)) := by
      apply le_antisymm <;> apply trials_mono (by linarith) (by linarith) <;>
        intro i u <;> rw [show n+1-i=n-i+1 by omega]
    rw [eq,add_comm]

end
end ThinMatmul.Border.Refresh
