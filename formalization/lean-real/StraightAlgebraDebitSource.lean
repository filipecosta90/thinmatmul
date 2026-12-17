import StraightAlgebraDebit

/-! The coefficient and stopping traces are independent of the fallback
row. The compiled source uses the all-zero ordinal address below. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 4000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale StoppedList
variable {n C I x y k m d t q L : ℕ} {ρ : ℝ}

def firstAddress (s : Fits I x y k) (t : ℕ) : Input (I^t) (x^t) (y^t) :=
  (⟨0,pow_pos s.copies _⟩,⟨0,pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).1) _⟩,
    ⟨0,pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).2) _⟩)

theorem Data.fallback (a : Data I x y k m) (n C d t : ℕ)
    (i j : Input (I^t) (x^t) (y^t)) :
    (a.powers n d t i).wires a.X.length = (a.powers n d t j).wires a.X.length ∧
      a.charge n d t i = a.charge n d t j ∧ a.labelFee n C d t i = a.labelFee n C d t j :=
  ⟨rfl,rfl,rfl⟩

theorem Book.independent (b : Book n) (h : b.Valid C L ρ) (hq : Φ n ≤ q) :
    ∀ fallback, b.debit h q = b.debitAt h q hq fallback := by
  intro fallback
  unfold Book.debit
  rw [dite_eq_left hq]
  rfl

attribute [local instance] decideTuple

theorem Data.source_eq (a : Data I x y k m) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (ok : a.Valid n d C) :
    let M := (a.sourceCode hn hc p s size ok).1
    let G := a.powers n d t (firstAddress s t)
    M.exponent = a.exponent*t ∧ HEq M.list (G.formula a.X.length) :=
  ⟨rfl,HEq.rfl⟩

end ThinMatmul.BudgetTransfer.Flat
