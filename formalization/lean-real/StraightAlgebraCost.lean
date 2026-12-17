import StraightAlgebraProjection

/-! Account for the path-dependent part of coefficient projection over
all selected moduli at a given catalog depth. The fixed multiplication
table does not depend on the tensor exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra SmoothOrders ShortListScale StoppedList
open Aspect.Scale (eraseSteps)
variable {m C t I x y k d n q N L : ℕ} {ρ : ℝ}

namespace AlgebraDots
private theorem pay {t N : ℕ} (room : 2^t ≤ N) (r : ℕ) : r^t ≤ N^r := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le t).trans ?_
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left room _

def unitFee (s b h r : ℕ) :=
  (s+2)*perProduct r*((s+1)*(b+2*h)+h+1)^2

theorem outer_bound (s P r b h a : ℕ) (room : 2^t ≤ N) :
    (r^t*((P+1)^t)^s)*((s*t+2)*perProduct a) * (width b h s t)^2 ≤
    unitFee s b h a * N^(r+(P+1)*s+3) := by
  have pos := (Nat.two_pow_pos _).trans_le room
  have low := Nat.lt_two_pow_self.le.trans room
  have w : r^t*((P+1)^t)^s ≤ N^(r+(P+1)*s) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (pay room r) (Nat.pow_le_pow_left (pay room (P+1)) _)
  have steps : s*t+2 ≤ (s+2)*N := by
    have := Nat.mul_le_mul_left s low
    rw [add_mul]
    omega
  have prec : width b h s t ≤ ((s+1)*(b+2*h)+h+1)*N := by
    have l : s*t+1 ≤ (s+1)*N := by
      have := Nat.mul_le_mul_left s low
      rw [add_mul]
      omega
    unfold width
    rw [add_mul _ 1 N,add_mul _ h N,one_mul, mul_right_comm (s+1) (b+2*h) N]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ l)
        (Nat.le_mul_of_pos_right _ pos)) (by omega)
  refine (Nat.mul_le_mul (Nat.mul_le_mul w (Nat.mul_le_mul_right _ steps))
    (Nat.pow_le_pow_left prec 2)).trans_eq ?_
  rw [pow_add N _ 3]
  unfold unitFee
  ring

end AlgebraDots

namespace FixedSeed
open AlgebraDots
variable (f : FixedSeed n d I x y k C m)

def labelFee (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :=
  let a := f.seed
  arithmetic a.layout (eraseSteps a.X) f.bands (a.wiringCode t dummy) n (ratio n d) *
    (width (bitCap n C) (commonBits n) a.X.length t)^2

def labelDegree :=
  let a := f.seed
  unitFee a.X.length (bitCap n C) (commonBits n) (Fourier.rank (orders m)) +
    (a.r+(a.P+1)*a.X.length+3)

theorem label_bound (tp : 0 < t) (room : 2^t ≤ N) (dummy : Input (I^t) (x^t) (y^t)) :
    f.labelFee t dummy ≤ N^f.labelDegree := by
  let a := f.seed
  let fs := eraseSteps a.X
  let p := a.wiringCode t dummy
  have h := arithmetic_le a.layout fs f.bands p n (ratio n d) f.small.X
  have count := wire_bound a.layout fs f.bands p n (ratio n d)
  have top := h.trans (Nat.mul_le_mul_right _ count)
  rw [show fs.length = a.X.length by simp [fs,eraseSteps]] at top
  have p2 := (Nat.le_self_pow tp.ne' _).trans room
  have pay := outer_bound a.X.length a.P a.r (bitCap n C) (commonBits n)
    (Fourier.rank (orders m)) room
  unfold labelDegree
  dsimp only
  rw [pow_add]
  exact ((Nat.mul_le_mul_right _ top).trans pay).trans (Nat.mul_le_mul_right _
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left p2 _)))

end FixedSeed

namespace Catalog
variable (c : Catalog n C L ρ)

def labelDegree := Finset.univ.sup fun i : DepthIndex n =>
  Finset.univ.sup fun j : choices n => ((c.row i).data j).labelDegree

theorem all_labels (room : 2^q ≤ N) (hq : Φ n ≤ q) :
    let row := c.row (c.select q hq)
    let t := copies n q
    ∀ dummy : Input (row.I^t) (row.x^t) (row.y^t),
      (∑ j, (row.data j).labelFee t dummy) ≤ (choices n).card * N^c.labelDegree := by
  intro row t dummy
  have p := parameters c.large hq
  have tq : t ≤ q := (ScanCost.cutoff_le_iff (Nat.pow_pos p.positive.1)).mpr
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.positive.1))
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) tq).trans room
  have per (j : choices n) : (row.data j).labelFee t dummy ≤ N^c.labelDegree := by
    apply ((row.data j).label_bound p.positive.2.1 ht dummy).trans
    apply Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le room)
    exact le_trans (Finset.le_sup (f:=fun j : choices n => (row.data j).labelDegree)
      (Finset.mem_univ j)) (Finset.le_sup (f:=fun i : DepthIndex n =>
        Finset.univ.sup fun j : choices n => ((c.row i).data j).labelDegree) (Finset.mem_univ _))
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j))
  simp

end Catalog
end ThinMatmul.BudgetTransfer
