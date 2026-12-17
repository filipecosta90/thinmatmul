import SectionThreeCoeff
import ScanTensor

/-! Word-indexed bilinear formulas in Section 3. Both input maps use the
same tensor evaluation as the saved scans in Appendix A. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial Border SharedScan
variable {K : Type} [Field K] {R m n d a h : ℕ} {L : Type}

theorem leading_sum {I : Type} [Fintype I] (p : I → K[X]) (t : I → K)
    (ok : ∀ i, Lead h (p i) (t i)) : Lead h (∑ i, p i) (∑ i, t i) := by
  unfold Lead at *
  rw [map_sum,Finset.mul_sum]
  exact Agree.sum _ _ ok

theorem flat {A B : Fin R → Fin m → K[X]} {Q : K[X]} (hq : Lead a Q 1)
    (agree : ∀ i j, Agree (h+1) (B i j) (A i j))
    (Y : Fin n → Fin R → K[X]) (Z : L → Fin R → K[X]) {t : Fin m → Fin n → L → K}
    (seed : ∀ i j k, Lead h (∑ w, A w i * Y j w * Z k w) (t i j k))
    (x : (Fin d → Fin m) → K) (y : (Fin d → Fin n) → K) (z : Fin d → L) :
    Lead ((a+h)*d)
      (∑ w : Fin d → Fin R,
        evaluate (fun _ : Fin d => fun i j => Q * B i j) w (fun u => C (x u)) *
        evaluate (fun _ : Fin d => fun i j => Y j i) w (fun v => C (y v)) *
        (∏ i, Z (z i) (w i)))
      (∑ u, ∑ v, (∏ i, t (u i) (v i) (z i)) * x u * y v) := by
  have per (u : Fin d → Fin m) (v : Fin d → Fin n) :=
    ((tensor_lead hq agree Y Z seed u v z).mul (Lead.exact (x u))).mul (Lead.exact (y v))
  have result := leading_sum _ _ fun u => leading_sum _ _ (per u)
  simp only [Nat.add_zero,Finset.sum_mul] at result
  have commute {U V W : Type} [Fintype U] [Fintype V] [Fintype W] (f : W → U → V → K[X]) :
      ∑ w, ∑ u, ∑ v, f w u v = ∑ u, ∑ v, ∑ w, f w u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [evaluate,Finset.sum_mul,Finset.mul_sum]
  rw [commute,Finset.sum_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using result

end ThinMatmul.SectionThree
