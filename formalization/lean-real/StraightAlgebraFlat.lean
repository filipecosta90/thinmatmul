import StraightAlgebraBook

/-! Across a finite book, all path projections together have a single
polynomial bound. Charge quadratic bit work per integer operation. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale StoppedList AlgebraDots
variable {m C t I x y k d n q N L : ℕ} {ρ : ℝ}

namespace Data
variable (a : Data I x y k m)

def labelFee (n C d t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :=
  arithmetic a.layout a.X a.bs (a.wiringCode t dummy) n (ratio n d) *
    (width (bitCap n C) (commonBits n) a.X.length t)^2

def labelDegree (n C : ℕ) :=
  unitFee a.X.length (bitCap n C) (commonBits n) (Fourier.rank (orders m)) +
    (a.r+(a.P+1)*a.X.length+3)

theorem label_bound (valid : a.Valid n d C) (tp : 0 < t) (room : 2^t ≤ N)
    (dummy : Input (I^t) (x^t) (y^t)) :
    a.labelFee n C d t dummy ≤ N^(a.labelDegree n C) := by
  let p := a.wiringCode t dummy
  have h := arithmetic_le a.layout a.X a.bs p n (ratio n d) valid.X
  have count := wire_bound a.layout a.X a.bs p n (ratio n d)
  have top := h.trans (Nat.mul_le_mul_right _ count)
  have p2 := (Nat.le_self_pow tp.ne' _).trans room
  have pay := outer_bound a.X.length a.P a.r (bitCap n C) (commonBits n)
    (Fourier.rank (orders m)) room
  unfold labelDegree
  rw [pow_add]
  exact ((Nat.mul_le_mul_right _ top).trans pay).trans (Nat.mul_le_mul_right _
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p2 _)))

end Data

namespace Book
variable (b : Book n)

def labelDegree (C : ℕ) := Finset.univ.sup fun i : DepthIndex n =>
  Finset.univ.sup fun j : choices n => ((b.row i).cell j).2.labelDegree n C

theorem all_labels (h : b.Valid C L ρ) (room : 2^q ≤ N) (hq : Φ n ≤ q) :
    let i := select h.large q hq
    let row := b.row i
    let t := copies n q
    ∀ dummy : Input (row.I^t) (row.x^t) (row.y^t),
      (∑ j, (row.cell j).2.labelFee n C i.val.val t dummy) ≤ (choices n).card * N^(b.labelDegree C) := by
  intro i row t dummy
  have p := parameters h.large hq
  have tq : t ≤ q := (ScanCost.cutoff_le_iff (Nat.pow_pos p.positive.1)).mpr
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.positive.1))
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) tq).trans room
  have per (j : choices n) : (row.cell j).2.labelFee n C i.val.val t dummy ≤ N^(b.labelDegree C) := by
    apply ((row.cell j).2.label_bound ((h.rows i).data j) p.positive.2.1 ht dummy).trans
    apply Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le room)
    exact le_trans (Finset.le_sup (f:=fun j : choices n => (row.cell j).2.labelDegree n C)
      (Finset.mem_univ j)) (Finset.le_sup (f:=fun l : DepthIndex n =>
        Finset.univ.sup fun j : choices n => ((b.row l).cell j).2.labelDegree n C) (Finset.mem_univ i))
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j))
  simp

end Book
end ThinMatmul.BudgetTransfer.Flat
