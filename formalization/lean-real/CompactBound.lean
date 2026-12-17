import CompactSeed
import PowerRegGuard

/-! Bound the sizes of both banks on the very table chosen for the power.
The input bound handles empty maps, the work bound handles active ones. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralAlgebra IntegralPlain SmoothOrders GroupedRect.Combine
variable {I x y k m n d C q t N D : ℕ}

theorem Data.compact_guard (a : Data I x y k m) (h : a.Valid n d C) (s : Fits I x y k)
    (p : WideList.Parameters n (Φ n) q t d) (room : 2^(n*q) ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    a.compact.u ≤ regBound C D N ∧ a.compact.v ≤ regBound C D N := by
  have t0 := p.positive.2.1
  have dq : d ≤ q := by
    rw [p.length]
    exact (ScanCost.cutoff_le_iff t0).mpr (Nat.le_mul_of_pos_right _ t0)
  have lo : I*(x*y) ≤ N^(D+(D+D)) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul ((Nat.le_self_pow t0.ne' _).trans sizes.1)
      (Nat.mul_le_mul ((Nat.le_self_pow t0.ne' _).trans sizes.2.1)
        ((Nat.le_self_pow t0.ne' _).trans sizes.2.2))
  have sm := (guarded_power p room).1
  have hi : I*(x*y)*2^(C*d) ≤ rankBound C D N := by
    rw [rankBound,pow_add,mul_comm C,pow_mul]
    refine Nat.mul_le_mul lo ((Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by decide) dq).trans sm) _).trans ?_)
    exact Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le sm) (by omega)
  have sum : I*(y*k)+a.rhs.work+(a.r+a.out.work) ≤ I*(x*y)*2^(C*d) := by
    have eq : factor C d = ((2^(C*d):ℕ):ℝ) := by
      rw [factor,← Nat.cast_mul,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
    have top : ((I*(y*k)+a.rhs.work:ℕ):ℝ) + ((a.r+a.out.work:ℕ):ℝ) ≤
        area I x y * factor C d := h.work
    rw [area,eq] at top
    exact_mod_cast top
  have area := (Nat.le_mul_of_pos_right (I*(x*y)) (Nat.two_pow_pos _)).trans hi
  obtain ⟨_,ky⟩ := le_min_iff.mp s.fits
  have v := (Nat.mul_le_mul_left I (Nat.mul_le_mul_left x ky)).trans area
  have first : a.rhs.trim.width ≤ I*(y*k)+1+a.rhs.work := by
    apply a.rhs.short.trans
    simp only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,le_refl]
  have last : a.out.trim.width ≤ I*(x*k)+1+a.out.work := by
    apply a.out.short.trans
    simp only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,le_refl]
  change a.rhs.trim.width ≤ regBound C D N ∧ a.out.trim.width ≤ regBound C D N
  unfold regBound
  constructor <;> omega

end ThinMatmul.BudgetTransfer.Flat
