import MeshArgs

/-! The degree used for precomputation can be absolute. The square of
the dyadic rate is at most 4n, while the fourth power of the logarithm
is at most 64n. No asymptotic cutoff for the loans is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}


theorem log_power (k : ℕ) (h : 8≤k) : k^4 ≤ 32*2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hi : 8≤k
    · have step : (k+1)^4 ≤ 2*k^4 := by
        have e := Nat.pow_le_pow_left (show 8*(k+1)≤9*k by omega) 4
        rw [mul_pow,mul_pow] at e
        omega
      rw [pow_succ 2 k]
      have := ih hi
      omega
    have eq : k=7 := by omega
    subst k; decide

theorem mesh_width (hn : 513≤n) : r n*ell n*ell n ≤ 16*n := by
  have small : 2^ell n ≤ 2*n := by
    have h := Nat.log2_self_le (show n-1 ≠ 0 by omega)
    rw [ell,pow_succ']
    omega
  have big : 8 ≤ ell n := by
    by_contra! no
    have h := (Population.ell_lower n).trans (Nat.pow_le_pow_right (by decide) no.le)
    omega
  have a := (Population.mesh_size (show 257≤n by omega)).2.2
  have b : (ell n)^4 ≤ 64*n := (log_power _ big).trans (by omega)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
  rw [show (r n * ell n * ell n)^2 = r n*r n*(ell n)^4 by ring]
  exact (Nat.mul_le_mul a b).trans_eq (by ring)

theorem fuel_degree {K : ℕ} (hk : 6000000 ≤ K) (hn : 513≤n) (budget : 2^(n*d) ≤ M) :
    fuel 150001 n d ≤ (M+2)^K := by
  have cap : Scale.capacity n ≤ 2^(n+2) := by
    unfold Scale.capacity SmoothOrders.reservation
    have h : 2^(n+1)/n^20 ≤ 2^(n+1) := Nat.div_le_self ..
    rw [pow_succ _ (n+1)]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_left (budget.trans (Nat.le_add_right M 2)) K)
  unfold fuel resources expense
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap (2*d)))).trans ?_
  unfold seed
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have price := Nat.mul_le_mul_right d (mesh_width hn)
  have nd : d ≤ n*d := Nat.le_mul_of_pos_left d (by omega)
  linarith only [price,nd,Nat.zero_le d,Nat.mul_le_mul_left (n*d) hk]

theorem fuel_bound (hn : 513≤n) (budget : 2^(n*d) ≤ M) :
    fuel 150001 n d ≤ (M+2)^6000000 :=
  fuel_degree le_rfl hn budget

end ThinMatmul.Aspect.Mesh
