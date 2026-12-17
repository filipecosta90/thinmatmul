import ChainNearlyLoad

/-! All three programs with a polynomial first-input grade budget.
The native matrix layout, term order, work bound on the two other
legs, and coefficient bounds are those of the graded construction. -/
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

private theorem fit_weight (hn : 513 ≤ n) (hc : 220 ≤ C) :
    n^(C/2) + C/2*n ≤ n^C := by
  have pos : 0 < n := by omega
  have pw := Nat.lt_two_pow_self (n:=C/2)
  have w := Nat.pow_le_pow_right pos (show C/2+1+1 ≤ C by omega)
  have f : C/2 ≤ n^(C/2) := pw.le.trans (Nat.pow_le_pow_left (by omega) _)
  have g := Nat.mul_le_mul_right n f
  have q := Nat.pow_le_pow_right pos (show C/2 ≤ C/2+1 by omega)
  have j := Nat.mul_le_mul_left (n^(C/2+1)) (show 2 ≤ n by omega)
  rw [pow_succ] at w
  rw [← pow_succ] at g
  omega

theorem graded_readers
    (order : let f := charge (paddedAt w)
             ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (ok : b.Ready R reader 7 (Initial.width n) (2^(M*d)) (n^29)
      (ChainRows.packing n d (paddedAt w) (fun _ => loose n M)) true) :
    ∃ q : Readers R.1 n d C (space L n d) (b.formula R reader) (n^C), q.Small := by
  obtain ⟨v⟩ := b.nearly_loaders R reader order hm hc ok
  exact v.readers_at (by omega) (fit_weight b.path.built.hn (by omega))

end
end ThinMatmul.BudgetTransfer.Packed
