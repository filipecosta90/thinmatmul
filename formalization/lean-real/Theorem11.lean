import RankLower
import ThinMatmulReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul

/-! The fixed width theorem for real exponents and ordinary Mathlib
matrices. All three constants are uniform in the coefficient field. -/
namespace ThinMatmul
universe u

namespace FixedWidth

theorem cover {β : ℝ} (hβ : β < 1/2) :
    ∃ p q : ℕ, 2*p < q ∧ β*q ≤ p := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/(1-2*β))
  have gap := (div_lt_iff₀ (by linarith : 0 < 1-2*β)).mp hp
  refine ⟨p,2*p+1,by omega,?_⟩
  push_cast
  linarith

theorem floor_width {β : ℝ} {p q N : ℕ} (h : β*q ≤ p) (hN : 0 < N) :
    ⌊(N:ℝ)^β⌋₊ ^ q ≤ N ^ p := by
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₀ : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_pow]
  calc
    _ ≤ ((N:ℝ)^β)^q := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (Real.rpow_nonneg h₀ _)) q
    _ = (N:ℝ)^(β*q) := (Real.rpow_mul_natCast h₀ _ _).symm
    _ ≤ (N:ℝ)^(p:ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ h
    _ = _ := Real.rpow_natCast _ _

theorem products {N M e r R : ℕ} (hp : 0 < e) (hn : 0 < N) (hr : 0 < r)
    (root : N ≤ r^e) (price : M*r ≤ N*N*(r+R)) :
    (M:ℝ) ≤ (N:ℝ)^2 * (1 + R*(N:ℝ)^(-(e:ℝ)⁻¹)) := by
  have he : (0:ℝ) < e := by exact_mod_cast hp
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have step : (N:ℝ)^((e:ℝ)⁻¹) ≤ r := by
    have h : (N:ℝ) ≤ (r:ℝ)^e := by exact_mod_cast root
    have u := Real.rpow_le_rpow hN.le h (inv_nonneg.mpr he.le)
    rwa [← Real.rpow_natCast_mul hR.le,mul_inv_cancel₀ he.ne',Real.rpow_one] at u
  have low := (inv_le_inv₀ hR (Real.rpow_pos_of_pos hN _)).mpr step
  rw [Real.rpow_neg hN.le]
  calc
    (M:ℝ) ≤ (N:ℝ)^2 * (1 + R * (r:ℝ)⁻¹) := by
      have h : (M:ℝ)*r ≤ (N:ℝ)*N*(r+(R:ℝ)) := by exact_mod_cast price
      apply le_of_mul_le_mul_right _ hR
      rw [mul_assoc,add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hR.ne',mul_one,sq]
      exact h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg R)) 1) (sq_nonneg _)

theorem matrix {K : Type u} [Field K] {N m z : ℕ}
    (C : FiniteFormula.Certificate .work K N m FixedExponent.t z) (ok : C.Correct)
    (X : Matrix (Fin N) (Fin N) K) (Y : Matrix (Fin N) (Fin m) K) :
    C.run X Y = X * Y := by
  rw [ok X Y]
  funext i j
  rw [Matrix.mul_apply]
  change ((List.finRange N).map (fun t => X i t * Y t j)).sum = _
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

end FixedWidth

/-- Theorem 1.1. The witness includes the full bilinear program.
W bounds its arithmetic work and R is the constant in the relative
excess of bilinear products. -/
theorem fixed_width {β : ℝ} (_h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (saving : ℝ) (W R z : ℕ), 0 < saving ∧
    ∀ (K : Type u) [Field K] (N : ℕ), 2 ≤ N →
    ∃ C : FiniteFormula.Certificate .work K N ⌊(N:ℝ)^β⌋₊ FixedExponent.t z,
      (∀ (X : Matrix (Fin N) (Fin N) K) (Y : Matrix (Fin N) (Fin ⌊(N:ℝ)^β⌋₊) K),
        C.run X Y = X * Y) ∧
      C.work ≤ W*N^2 ∧ (C.products:ℝ) ≤ (N:ℝ)^2 * (1 + R*(N:ℝ)^(-saving)) := by
  obtain ⟨p,q,half,le⟩ := FixedWidth.cover hβ
  obtain ⟨e,W,R,he,build⟩ := RealScores.fixed_exponent.{u} half
  refine ⟨(e:ℝ)⁻¹,W,R,4*p,inv_pos.mpr (by exact_mod_cast he),?_⟩
  intro K _ N hN
  have hn : 0 < N := by omega
  obtain ⟨C,r,ok,hr,root,cost,work⟩ := build K N _ hn (FixedWidth.floor_width le hn)
  exact ⟨C,FixedWidth.matrix C ok,by rwa [sq],FixedWidth.products he hn hr root cost⟩

end ThinMatmul
