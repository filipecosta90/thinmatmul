import StripTensor

/-! Groups of column blocks add their partial products on the contraction
index. The direct outer formula has one term per contraction block and row. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ThinMatmul.Border.Strip
universe u
variable {K : Type u} [Field K] {M P k J : ℕ} {ν s : ℝ}

def batch (P V : ℕ) := ⌈(P:ℝ)/V⌉₊
def filled (P : ℕ) (V : Box) (J : ℕ) := V 1*(J / batch P (V 2))

theorem direct_rank (K : Type u) [Field K] (a b : ℕ) :
    Ranked (a*b) (multiplication K a b 1) := by
  obtain ⟨Q,ok,eq,_⟩ := Straight.vector a b
  rw [← eq]
  exact (exact_terms (Cascade.decompose K ok)).ranked

theorem fill {V : Box} {T : Tensor K} (h : AtOne T) (wide : k ≤ V 0) :
    Deg (source T V J) (multiplication K (filled P V J) P k) := by
  by_cases zero : V 2 = 0
  · have eq : filled P V J = 0 := by simp [filled,batch,zero]
    rw [eq]
    refine ⟨⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩,0,?_⟩
    intro i
    exact i.1.elim0
  have vp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero zero)
  have cover : P ≤ V 2*batch P (V 2) := by
    rw [Nat.mul_comm]
    exact_mod_cast (div_le_iff₀ vp).mp (Nat.le_ceil ((P:ℝ)/V 2))
  exact consume h (direct_rank K (J / batch P (V 2)) (batch P (V 2)))
    (Nat.div_mul_le_self ..) cover (by rwa [Nat.mul_one])

theorem batch_estimate {V : ℕ} (p : 0 < P) (bound : (V:ℝ) ≤ P*ν) :
    (J:ℝ)*V ≤ ((J / batch P V:ℕ)+1:ℝ)*P*(1+ν) := by
  by_cases z : V = 0
  · subst V
    have np := nonneg_of_mul_nonneg_right ((Nat.cast_zero (R:=ℝ)).ge.trans bound)
      (Nat.cast_pos.mpr p)
    rw [Nat.cast_zero,mul_zero]
    positivity
  have vp : 0 < (V:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  have bp : 0 < batch P V := Nat.ceil_pos.mpr (by positivity)
  have cover : J ≤ (J / batch P V+1)*batch P V := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]
    have h := Nat.div_add_mod J (batch P V)
    have m := Nat.mod_lt J bp
    omega
  have cover' : (J:ℝ) ≤ ((J / batch P V:ℕ)+1:ℝ)*batch P V := by exact_mod_cast cover
  have upper : (batch P V:ℝ)*V ≤ (P:ℝ)*(1+ν) := by
    have u := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (P:ℝ)/V)).le vp.le
    rw [add_mul,div_mul_cancel₀ _ vp.ne',one_mul] at u
    unfold batch
    linarith only [u,bound]
  calc
    _ ≤ ((J / batch P V:ℕ)+1:ℝ)*batch P V*V := mul_le_mul_of_nonneg_right cover' vp.le
    _ = ((J / batch P V:ℕ)+1:ℝ)*((batch P V:ℝ)*V) := by ring
    _ ≤ ((J / batch P V:ℕ)+1:ℝ)*((P:ℝ)*(1+ν)) := mul_le_mul_of_nonneg_left upper (by positivity)
    _ = _ := by ring

end ThinMatmul.Border.Strip
