import TrialMeter
import SeedSupply

/-! Aggregate work by actual aspect ratio, retained depth and prime.
A scale without retained rows contributes nothing. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Cascade.Compile
variable {n N L t D : ℕ}

abbrev Price (n t N : ℕ) := Aspect n t → PageIndex n N → choices n → ℕ

def Price.total (price : Price n t N) :=
  ((aspectList n t).map fun j => ((List.finRange (pageCount n N)).map fun a =>
    ((primes n).entries.map fun i => price j a i).sum).sum).sum

def volumeFee (F : ℕ → ℕ) (N : ℕ) := 2*(8*N) * (((8*N)^26+3)*F N)

theorem volumeFee_poly {F : ℕ → ℕ} (h : Poly F) : Poly (volumeFee F) :=
  let n := (Poly.constant 8).mul Poly.linear
  ((Poly.constant 2).mul n).mul (((n.power 26).add (Poly.constant 3)).mul h)

open Sweep
theorem Price.bounded (price : Price n t N) {F : ℕ → ℕ} (hn : 513 ≤ n)
    (ok : ∀ j a i, price j a i ≤ F N) :
    price.total ≤ volumeFee F N := by
  have page (j : Aspect n t) (a : PageIndex n N) :
      ((primes n).entries.map fun i => price j a i).sum ≤ ((8*N)^26+3)*F N := by
    have small := (Sweep.room hn (depthIndex a).property (page_budget hn a)).1
    have num : (primes n).entries.length ≤ (8*N)^26+3 := by
      simp only [primes,IntegralPlain.indices,Finset.length_sort,Finset.card_univ,Fintype.card_coe]
      rw [SmoothOrders.choices,Nat.primesLE_eq_filter_range]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_range]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left small 26) 3
    exact (sum_bounded _ _ (fun i _ => ok j a i)).trans (Nat.mul_le_mul_right _ num)
  have top : (aspectList n t).length * pageCount n N ≤ 2*(8*N) :=
    (Nat.mul_le_mul_right _ (aspect_num n t)).trans ((scale_rows (by omega) N).trans
      (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  unfold Price.total volumeFee
  refine (sum_bounded _ _ (fun j _ =>
    (sum_bounded _ _ (fun a _ => page j a)).trans (by rw [List.length_finRange]))).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ top

end ThinMatmul.BudgetTransfer.Flat
