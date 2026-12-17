import ColumnXBill
import ChainCost

/-! Mesh length and final conversion of the three integer charges
to the simultaneous array budget. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralAlgebra.Initial (radius)
open PackedFourier (Ticket trace)
open PackedBranch (batches)
open Population (ell r)
open SingleRun (Three columns radix integers)
open BudgetTransfer (bitCap)
open ShortListScale (Φ)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d M C : ℕ}

theorem packing_length (hn : 257 ≤ n) (a : Three n d μ) :
    a.lists.length * ell n ≤ 9*r n := by
  have h : (SingleRun.mesh n).length * ell n ≤ 3*r n := by
    change ((SingleRun.high n).length+1)*ell n ≤ _
    rw [Nat.add_mul,one_mul]
    have := SingleRun.high_length hn
    have := SingleRun.ell_le_r n
    omega
  simp only [SingleRun.Three.lists,SingleRun.Trace.lists,List.length_append,List.length_map,
    List.length_reverse,Nat.add_mul]
  omega

theorem packing_grade (hn : 513 ≤ n) {t : ℕ} (length : t*ell n ≤ 9*r n) (M : ℕ) :
    120000*n + (t * (M*r n + 4)+3)*ell n ≤ (36*M+120100)*n := by
  have e := Population.mesh_size (show 257 ≤ n by omega)
  have eg := (SingleRun.ell_le_r n).trans e.2.1
  have h : t*ell n*r n ≤ 36*n := by
    have k := Nat.mul_le_mul_right (r n) length
    rw [Nat.mul_assoc 9] at k
    omega
  have le := Nat.mul_le_mul_left M h
  rw [show M*(36*n) = 36*M*n by ring] at le
  rw [show (t*(M*r n+4)+3)*ell n =
    M*(t*ell n*r n)+4*(t*ell n)+3*ell n by ring,Nat.add_mul  _ 120100]
  omega

theorem packing_work (hn : 513 ≤ n) (hu : d ≤ n^5)
    {t : ℕ} (length : t*ell n ≤ 9*r n) (hm : 1001 ≤ M) :
    120000*n*d*radius n+27*d+t*(n^M+4)+3 ≤ n^(M+2) := by
  have h₁ : 120000*n*d*radius n ≤ n^M := by
    have hi : 120000 ≤ n^2 := by nlinarith
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right n hi) hu)
      (IntegralAlgebra.Initial.radius_bound hn).2).trans ?_
    rw [← Nat.pow_succ,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 27*d ≤ n^M := by
    refine (Nat.mul_le_mul (show 27 ≤ n by omega) hu).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have len : t ≤ 9*n := (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
    (length.trans (Nat.mul_le_mul_left _ (Population.mesh_size (show 257 ≤ n by omega)).2.1))
  have large : 4 ≤ n^M := (show 4 ≤ n by omega).trans (Nat.le_self_pow (by omega) _)
  have x := Nat.mul_le_mul len (show n^M+4 ≤ 2*n^M by omega)
  rw [show 9*n*(2*n^M) = 18*(n*n^M) by ring] at x
  have tail : n^M ≤ n*n^M := Nat.le_mul_of_pos_left _ (by omega)
  have step := Nat.mul_le_mul_right (n*n^M) (show 21 ≤ n by omega)
  rw [show n^(M+2) = n*(n*n^M) by ring]
  omega

theorem packing_allowance {w : Limit}
    (hn : 513 ≤ n) (hd : n ≤ d) (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (steps : w.steps ≤ n^(M+2)) (grade : w.grade*ell n ≤ (36*M+120100)*n)
    (power : w.power ≤ n^(M+2)) :
    Paid n d C (2^(M*d)) w := by
  have grown : n^(M+2) ≤ n^(36*M+120100) := Nat.pow_le_pow_right (by omega) (by omega)
  have le : n^(M+2) ≤ bitCap n (36*M+120100) := by
    have h : n ≤ 2^(Φ n) :=
      (Nat.le_mul_of_pos_right n (show 0 < BlockVariance.sigma n by
        have := (BlockVariance.parameters hn).1; omega)).trans (Nat.lt_two_pow_self).le
    rw [bitCap,Nat.mul_comm,pow_mul]
    exact grown.trans (Nat.pow_le_pow_left h _)
  have big := allowance hn hd (by omega) hc (steps.trans grown) grade (power.trans le)
  have more := Nat.mul_le_mul_right d (show 2 ≤ M by omega)
  have bound : 2^n + 2^n / n^20 ≤ 2^(M*d) := by
    have lt := Nat.div_le_self (2^n) (n^20)
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ M*d by omega)
    rw [pow_succ] at high
    omega
  have hh : 2^(M*d) ≤ 2^((36*M+120100)*d) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨bound,big.depth,big.grade,?_,big.power⟩
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _)))) big.vector

end
end ThinMatmul.ChainRows
