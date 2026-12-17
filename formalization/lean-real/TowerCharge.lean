import TowerQuery
import StraightAlgebraDots

/-! Materialize the full structure tensor and one root power on an
input factor list. All charges are for integer operations, including
repeated construction of suffix ranks and prime powers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.IntegralAlgebra.Digits
open Fourier (Order rank common)
open SmoothOrders BudgetTransfer.AlgebraDots
variable {M e : ℕ}

def rootEntry (l : List Order) (p : Fourier.Part l) (e : ℕ) (i : Fin (rank l)) : ℤ × Meter :=
  let a := repeatMul p.q.p p.q.a
  let b := repeatMul p.q.p p.b
  let n := a.1 / b.1 * e
  let v := lookup l i.val (.single p.q n)
  (v.1,a.2 ⋄ b.2 ⋄ ⟨5,max n (max p.b e)⟩ ⋄ v.2)

theorem rootEntry_eq (l : List Order) (p : Fourier.Part l) (e : ℕ) (i : Fin (rank l)) :
    (rootEntry l p e i).1 = power l p e i := by
  simp only [rootEntry,(repeat_spec p.q.p p.q.prime_pos p.q.a).1,
    (repeat_spec p.q.p p.q.prime_pos p.b).1,lookup_variable]
  rfl

def table (l : List Order) : Table (rank l) :=
  save fun i => save fun j => save fun k => (lookup l i.val (.basis j.val k.val)).1

def vector (l : List Order) (p : Fourier.Part l) (e : ℕ) : Row (rank l) :=
  save fun i => (rootEntry l p e i).1

theorem table_eq (l : List Order) : table l = constants (A l).D := by
  funext i j k
  simp only [table,save_eq,lookup_tensor,tensor_eq]
  rfl

theorem vector_eq (p : Part M) (e : ℕ) :
    vector (orders M) p e = coordinates (tower M).D (root p ^ e) := by
  funext i
  simp only [vector,save_eq,rootEntry_eq,power_eq]
  rfl

/-- Upper bound on one lookup, including integer indexing and writing the
result, in the quadratic bit-width charge. -/
def perEntry (M e : ℕ) :=
  (1+M*level M + 2*(M+1)+16) * (M.log2 + e.log2 + 5)^2

theorem charge {v : Meter} (w : v.steps ≤ 1+M*level M + 2*(M+1)+16)
    (peak : v.peak ≤ 2*M+M*e) : v.bill ≤ perEntry M e := by
  have p : 2 ≤ 2^(e.log2+1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ e.log2+1 by omega)
  have s : e+2 ≤ 2^(e.log2+2) := by
    have t : e < 2^(e.log2+1) := Nat.lt_log2_self
    rw [pow_succ _ (e.log2+1)]
    omega
  have h : v.peak < 2^(M.log2+1 + (e.log2+2)) := by
    apply lt_of_le_of_lt peak
    rw [show 2*M+M*e = M*(e+2) by ring,pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by omega))
      (Nat.mul_le_mul_left _ s)
  apply Nat.mul_le_mul w
  apply Nat.pow_le_pow_left
  by_cases z : v.peak = 0
  · simp [z]
  have := (Nat.log2_lt z).mpr h
  omega

theorem lookup_bill (l : List Order) (small : common l ≤ M) (e : ℕ) (i j k : Fin (rank l)) :
    (lookup l i.val (.basis j.val k.val)).2.bill ≤ perEntry M e := by
  have lt (x : Fin (rank l)) := x.isLt.le.trans ((Fourier.rank_le l).trans small)
  obtain ⟨_,steps,peak⟩ := lookup_spec (Z:=M*e) l small _ (lt i) (.basis j k) ⟨lt j,lt k⟩
  have := Nat.mul_le_mul_right (level M) (show l.length ≤ M by
    have := (length_bound l).trans small; omega)
  exact charge (by omega) peak

theorem root_bill (l : List Order) (small : common l ≤ M) (p : Fourier.Part l)
    (e : ℕ) (i : Fin (rank l)) : (rootEntry l p e i).2.bill ≤ perEntry M e := by
  obtain ⟨ac,aw,ah⟩ := repeat_spec p.q.p p.q.prime_pos p.q.a
  obtain ⟨bc,bw,bh⟩ := repeat_spec p.q.p p.q.prime_pos p.b
  have limit := order_bound small p.q p.chosen
  have la := (exponents p.q).2.trans limit
  have lb := p.le.trans la
  have bcap := (Nat.pow_le_pow_right p.q.prime_pos p.le).trans limit
  have scale := Nat.mul_le_mul_right e ((Nat.div_le_self p.q.size p.size).trans limit)
  have he : e ≤ M*e := Nat.le_mul_of_pos_left _ ((common_pos l).trans_le small)
  obtain ⟨_,steps,peak⟩ := lookup_spec (Z:=M*e) l small _
    (i.isLt.le.trans ((Fourier.rank_le l).trans small)) (.single p.q _) ⟨limit,scale⟩
  have := Nat.mul_le_mul_right (level M) (show l.length ≤ M by
    have := (length_bound l).trans small; omega)
  apply charge
  · simp only [rootEntry,Meter.thenDo,ac,bc,aw,bw]
    change _ + (lookup l i.val (.single p.q (p.q.size / p.size * e))).2.steps ≤ _
    omega
  · have a' := ah.trans limit
    have b' := bh.trans bcap
    simp only [rootEntry,Meter.thenDo,ac,bc,max_le_iff]
    unfold Fourier.Part.size Fourier.Order.size at *
    omega

def sumRange (a : ℕ) (f : Fin a → ℕ) := ((List.finRange a).map f).sum

private theorem sum_bound {a b : ℕ} (f : Fin a → ℕ) (h : ∀ i, f i ≤ b) :
    sumRange a f ≤ a*b := by
  have t (xs : List (Fin a)) : (xs.map f).sum ≤ xs.length*b := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
      exact Nat.add_le_add (h x) ih
  simpa only [sumRange,List.length_finRange] using t (List.finRange a)

/-- One rank computation and the bills for all returned entries. -/
def cost (l : List Order) (p : Fourier.Part l) (e : ℕ) :=
  (suffix l).2.bill +
  (sumRange (rank l) fun i => sumRange (rank l) fun j => sumRange (rank l)
    fun k => (lookup l i.val (.basis j.val k.val)).2.bill) +
  (sumRange (rank l) fun i => (rootEntry l p e i).2.bill)

theorem cost_le (l : List Order) (small : common l ≤ M) (p : Fourier.Part l) (e : ℕ) :
    cost l p e ≤ (1 + M^3 + M)*perEntry M e := by
  have hr := (Fourier.rank_le l).trans small
  have hl := (length_bound l).trans small
  have h : (suffix l).2.bill ≤ perEntry M e := by
    obtain ⟨_,w,hp⟩ := suffix_spec l small
    have m := Nat.mul_le_mul (show l.length ≤ M by omega) (show M+8 ≤ level M by unfold level; omega)
    exact charge (by omega) (by omega)
  rw [add_mul,add_mul,one_mul,show M^3 * perEntry M e = M*(M*(M*perEntry M e)) by ring]
  unfold cost
  refine Nat.add_le_add (Nat.add_le_add h ?_) ?_
  · refine le_trans (sum_bound _ fun i => ?_) (Nat.mul_le_mul_right _ hr)
    refine le_trans (sum_bound _ fun j => ?_) (Nat.mul_le_mul_right _ hr)
    exact le_trans (sum_bound _ (lookup_bill l small e i j)) (Nat.mul_le_mul_right _ hr)
  · exact le_trans (sum_bound _ (root_bill l small p e)) (Nat.mul_le_mul_right _ hr)

/-- On the factor list of the common modulus the integer evaluation gives
exactly the constants used by the projected dot products and the full
root-power vector. The bound is polynomial in the modulus and the bit
length of the exponent. -/
theorem enumerate (hm : 0 < M) (p : Part M) (e : ℕ) :
    table (orders M) = constants (tower M).D ∧
    vector (orders M) p e = coordinates (tower M).D (root p ^ e) ∧
    (∀ i j, narrow (table (orders M) i j) 0) ∧ narrow (vector (orders M) p e) 0 ∧
    cost (orders M) p e ≤ (1 + M^3 + M)*perEntry M e := by
  refine ⟨table_eq _,vector_eq p e,?_,?_,cost_le _ (common_eq hm).le p e⟩
  · rw [table_eq]
    exact fun i j k => structure_constant i j k
  · rw [vector_eq]
    exact fun i => root_power p e i

end ThinMatmul.IntegralAlgebra.Digits
