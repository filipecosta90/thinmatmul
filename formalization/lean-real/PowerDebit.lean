import PowerCharge
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders IntegralPlain StoppedList
open Cascade.Compile (Poly)
variable {n q C L N D : ℕ} {ρ : ℝ}
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

def ceiling (C D N : ℕ) :=
  N^3000 * (testFee C D N + 2400*2401*2403^2*N^13) +
    N^3000 * labelCap C D N + combCap C N

theorem ceiling_poly (C D : ℕ) : Poly (ceiling C D) := by
  have h := Poly.linear.power 3000
  have a := (Poly.constant (2400*2401*2403^2)).mul (Poly.linear.power 13)
  exact ((h.mul ((testFee_poly C D).add a)).add (h.mul (labelCap_poly C D))).add (combCap_poly C)

theorem Book.uniform_debit (b : Book n) (h : b.Valid C L ρ) (room : 2^(n*q) ≤ N)
    (deg : Degree n L (catalogCost L C) (D*n)) : b.debit h q ≤ ceiling C D N := by
  unfold debit
  split
  · next large =>
    let i := Book.select h.large q large
    let e := b.row i
    let t := copies n q
    suffices ∀ fallback, b.debitAt h q large fallback ≤ ceiling C D N from this _
    intro fallback
    have p : WideList.Parameters n (Φ n) q t i.val.val := parameters h.large large
    have ok : e.Valid i.val.val C L ρ := h.rows i
    have fits := e.base_power ok h.large h.time h.reserve h.lo h.hi p deg room
    have sm := (guarded_power p room).1
    have cnt := (common_limit (C:=C) h.large large sm).1
    have graph : PacketCost.operations n C t * (PacketCost.bits n C t)^2 ≤
        2400*2401*2403^2*N^13 := by
      obtain ⟨_,op,width⟩ := PacketCost.resources (C:=C) p sm
      exact (Nat.mul_le_mul op (Nat.pow_le_pow_left width 2)).trans_eq (by ring)
    have bound (j : choices n) := (e.cell j).2.uniform_charge (ok.data j) h.large h.time p
      ok.fits room fits fallback
    have proj (j : choices n) := (e.cell j).2.uniform_labels (ok.data j) h.large p ok.fits
      room (e.modulus_le ok h.large p j) fits fallback
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (e.uniform_coefficients ok h.large p room)
    · refine le_trans ?_ (Nat.mul_le_mul_right _ cnt)
      apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => Nat.add_le_add (bound j) graph))
      simp
    · refine le_trans ?_ (Nat.mul_le_mul_right _ cnt)
      apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => proj j))
      simp
  exact Nat.zero_le _

end ThinMatmul.BudgetTransfer.Flat
