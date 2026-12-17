import MeshArgs

/-! A replay may contain zero dimensional intermediate matrices. Bound
the width of each tape from its actual three dimensions in addition to
its work. Each returned batch dimension is the product of two arguments. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5600
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {a b c M e C : ℕ} {ad : Filtered C}

namespace Script
theorem surface (p : Script C ad a b c) (small : ∀ j∈p.args,j≤M) :
    a ≤ (M+2)^2 ∧ b ≤ (M+2)^2 ∧ c ≤ (M+2)^2 := by
  have basic : M ≤ (M+2)^2 := (Nat.le_add_right M 2).trans (Nat.le_self_pow (by decide) _)
  cases p with
  | direct a b c =>
    exact ⟨(small a (by simp [args])).trans basic,(small b (by simp [args])).trans basic,
      (small c (by simp [args])).trans basic⟩
  | tile w _ _ _ _ _ =>
    exact ⟨(small _ (by simp [args])).trans basic,(small _ (by simp [args])).trans basic,
      (small _ (by simp [args])).trans basic⟩
  | orient w _ =>
    exact ⟨(small _ (by simp [args])).trans basic,(small _ (by simp [args])).trans basic,
      (small _ (by simp [args])).trans basic⟩
  | batch w _ _ _ u _ _ _ =>
    rw [pow_two]
    refine ⟨Nat.mul_le_mul ?_ ?_,Nat.mul_le_mul ?_ ?_,Nat.mul_le_mul ?_ ?_⟩ <;>
      exact (small _ (by simp [args])).trans (Nat.le_add_right _ _)

theorem area_le (p : Script C ad a b c) (small : ∀ j∈p.args,j≤M) :
    area a b c ≤ (M+2)^4 := by
  obtain ⟨x,y,z⟩ := p.surface small
  rw [show 4=2+2 by rfl,pow_add]
  exact max_le (max_le (Nat.mul_le_mul x y) (Nat.mul_le_mul y z)) (Nat.mul_le_mul x z)

theorem record_le (p : Script C ad a b c) (small : ∀ j∈p.args,j≤M) (he : 20 ≤ e)
    (work : p.run.P.work ≤ (M+2)^e) {old : ℕ} (before : old ≤ (M+2)^e) :
    p.run.record old ≤ (M+2)^((e+1)*8) := by
  have width : p.run.toNamed.emit.width a b c ≤ 1*(M+2)^(e+1) := by
    rw [one_mul,Named.width]
    exact (max_le work ((p.area_le small).trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have lim : 1 + max old p.run.P.work ≤ (M+2)^(e+1) := by
    rw [pow_succ]
    have two := Nat.mul_le_mul_left ((M+2)^e) (show 2 ≤ M+2 by omega)
    have := Nat.pow_pos (n:=e) (show 0 < M+2 by omega)
    omega
  have big : Named.price 1 64 ≤ (M+2)^(e+1) := by
    have k : Named.price 1 64 ≤ 2^20 := by decide
    exact k.trans ((Nat.pow_le_pow_left (by omega : 2 ≤ M+2) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have prod := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left lim 4)
  rw [pow_mul]
  exact p.run.toNamed.amortize width (by positivity) prod prod big (by decide)

end Script
end ThinMatmul.Aspect.Mesh
