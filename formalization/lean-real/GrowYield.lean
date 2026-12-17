import GrowReward
import StripFinalBlocks
/-! Statewise continuation. A branch earns rows, so an unfinished
sum of matrix tensors never needs an individual rank bound for each
summand. The same second input serves all the resulting rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}

def area (V : Box) (J : ℕ) := (J:ℝ)*V 1*V 2

def Earn (K : Type u) [Field K] (V : Box) (J P k : ℕ) (v : ℝ) :=
  ∃ h : ℕ, Deg (pool K V J) (multiplication K h P k) ∧ area V J * v ≤ h*(P:ℝ)

theorem free (loss : α ≤ 0) : Earn K V J P k α := by
  refine ⟨0,⟨⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩,0,?_⟩,?_⟩
  · intro i;exact i.1.elim0
  rw [Nat.cast_zero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by unfold area;positivity) loss

theorem Earn.less (w : Earn K V J P k α) (h : ε ≤ α) : Earn K V J P k ε := by
  obtain ⟨m,f,e⟩ := w
  exact ⟨m,f,(mul_le_mul_of_nonneg_left h (by unfold area;positivity : 0 ≤ area V J)).trans e⟩

theorem finish (hp : 0 < P) (hn : ν ≤ 1) (wide : k ≤ V 0)
    (small : (V 2:ℝ) ≤ ν*P) (many : (P:ℝ) ≤ ν*(J:ℝ)*V 2) :
    Earn K V J P k (1-2*ν) := by
  have one : AtOne (diag K 1) := ⟨0,0,0,by simp⟩
  have cut : 1*J ≤ J := by simp
  have der := issue (V:=V) (show Ranked 1 (diag K 1) from Deg.refl _) cut
  refine ⟨_,der.trans (Strip.fill one wide),?_⟩
  have exact' := Strip.batch_estimate (J:=J) hp (show (V 2:ℝ) ≤ P*ν by rwa [mul_comm])
  let v := ((J / Strip.batch P (V 2) : ℕ):ℝ)
  have p : (J:ℝ)*V 2*(1-ν) ≤ (v+1)*P := by
    have e := mul_le_mul_of_nonneg_right exact' (sub_nonneg.mpr hn)
    have z : 0 ≤ ν^2*(v+1)*P := by unfold v;positivity
    dsimp [v] at *
    linarith only [exact',e,z]
  have w : (J:ℝ)*V 2*(1-2*ν) ≤ v*P := by linarith only [many,p]
  unfold area Strip.filled
  rw [Nat.cast_mul]
  unfold v at w
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (V 1))]

theorem combine_rows {Y : Law ι} {T : ι → Tensor K} {R : ι → ℝ} {m : ℝ}
    (base : Deg (pool K V J) (Y.U.full T))
    (one : ∀ i ∈ Y.U.keys, AtOne (T i))
    (low : ∀ i ∈ Y.U.keys, A*Y.mass i ≤ area (Y.U.dots i) (Y.U.count i))
    (nn : 0 ≤ A) (mass : ∀ i ∈ Y.U.keys, 0 ≤ Y.mass i) (paid : m ≤ A * Y.test R)
    (step : ∀ i ∈ Y.U.keys, Earn K (Y.U.dots i) (Y.U.count i) P k (R i)) :
    ∃ h : ℕ, Deg (pool K V J) (multiplication K h P k) ∧ m ≤ h*(P:ℝ) := by
  choose! h good pay using step
  have rows := Strip.collect_rows Y.U.keys (Y.U.item T) h P k
    (fun i hi => (take_matrix _ _ (one i hi)).trans (good i hi))
  refine ⟨_,base.trans rows,paid.trans ?_⟩
  rw [Law.test,←totalWeight.factor]
  have each (i : ι) (hi : i ∈ Y.U.keys) : A*(Y.mass i*R i) ≤ (h i:ℝ)*P := by
    rw [←mul_assoc]
    by_cases hz : 0 ≤ R i
    · exact (mul_le_mul_of_nonneg_right (low i hi) hz).trans (pay i hi)
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg nn (mass i hi)) (by linarith)).trans (by positivity)
  refine (totalWeight.mono _ each).trans_eq ?_
  unfold totalWeight
  simp [List.sum_map_mul_right,Function.comp_def]

end ThinMatmul.Border.Grow
