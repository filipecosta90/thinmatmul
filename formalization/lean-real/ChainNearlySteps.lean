import ChainNearlyBill

/-! Width-independent coarse grade and depth allowances for the
graded residue stages. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra IntegralLayers Layer WindowPower
open Initial (matrixRows MatrixSlot)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge)
open PackedBranch (Group)
open PackedFourier (Ticket)
open SingleRun (Three transforms)
open ShortListScale (Φ)
open RunLoans (final)
open StoppedList (Input)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C Q p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (reader : Group.Reader (K R.1))

include b in
theorem loose_steps (hm : 1001 ≤ M) {l : List PackedHistory.Batch} (hl : l ∈ a.lists) :
    1 + (l.map PackedHistory.Batch.s).sum * (Initial.radius n * 2) ≤ n^M := by
  have hn := b.path.built.hn
  have le := b.batch_sum hl
  have pos : 0 < Initial.radius n * 2 := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  have h := Nat.mul_le_mul le (Nat.mul_le_mul (Initial.radius_bound hn).2 (show 2 ≤ n by omega))
  rw [Nat.add_mul,one_mul,← pow_succ,← pow_add] at h
  have k := Nat.pow_le_pow_right (by omega : 0 < n) (show 100+(24+1) ≤ M by omega)
  omega

end
end ThinMatmul.BudgetTransfer.Packed
