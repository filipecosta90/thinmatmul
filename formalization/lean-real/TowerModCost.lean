import TowerModVector

/-! Integer cost of a modular tower product after a single construction
of the structure constants. Each multiplication, addition, and remainder
is charged the square of the allowed signed operand width. Every inner
and outer dot-product partial sum is covered, independent of the original
heights of x and y. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.IntegralAlgebra
open Fourier (Order rank common)
open SmoothOrders (orders)
open BudgetTransfer.AlgebraDots
variable {M q b k r : ℕ}

namespace Digits

def tableCost (l : List Order) :=
  (suffix l).2.bill +
    (sumRange (rank l) fun i => sumRange (rank l) fun j => sumRange (rank l)
      fun k => (lookup l i.val (.basis j.val k.val)).2.bill)

private theorem sum_le {a c : ℕ} (f : Fin a → ℕ) (h : ∀ i, f i ≤ c) :
    sumRange a f ≤ a*c := by
  have t (xs : List (Fin a)) : (xs.map f).sum ≤ xs.length*c := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_)]
      exact Nat.add_le_add (h x) ih
  simpa only [sumRange,List.length_finRange] using t (List.finRange a)

theorem tableCost_le (l : List Order) (small : common l ≤ M) :
    tableCost l ≤ (1 + M^3)*perEntry M 0 := by
  have hr := (Fourier.rank_le l).trans small
  have hl := (length_bound l).trans small
  have h : (suffix l).2.bill ≤ perEntry M 0 := by
    obtain ⟨_,w,hp⟩ := suffix_spec l small
    have m := Nat.mul_le_mul (show l.length ≤ M by omega) (show M+8 ≤ level M by unfold level; omega)
    exact charge (by omega) (by omega)
  rw [add_mul,one_mul,show M^3 * perEntry M 0 = M*(M*(M*perEntry M 0)) by ring]
  refine Nat.add_le_add h ?_
  refine le_trans (sum_le _ fun i => ?_) (Nat.mul_le_mul_right _ hr)
  refine le_trans (sum_le _ fun j => ?_) (Nat.mul_le_mul_right _ hr)
  exact le_trans (sum_le _ (lookup_bill l small 0 i j)) (Nat.mul_le_mul_right _ hr)

/-- The case M = 1 has no prime-power factors but still has a unit
coordinate and one structure constant. -/
theorem table_bound (hm : 0 < M) :
    tableCost (orders M) ≤ (1 + M^3)*perEntry M 0 :=
  tableCost_le _ (SmoothOrders.common_eq hm).le

end Digits

namespace Modular

def price (b k : ℕ) (T : Table r) (u v : Row r) :=
  (cost T u v + r)*(b+b+2*k+3)^2

def ceiling (r b k : ℕ) := (r*(r*(2*r)+2*r)+r)*(b+b+2*k+3)^2

theorem price_eq (b k : ℕ) (T : Table r) (u v : Row r) :
    price b k T u v = ceiling r b k := by rw [price,cost_eq,ceiling]

theorem encode_narrow (hq : 0<q) (sq : q ≤ 2^b) (x : E M) : narrow (encode q x) b := by
  intro i
  change ((tower M).D.coord i (rep q x)).natAbs ≤ 2^b
  have := bounded hq x i
  omega

theorem product_safe (hm : 0<M) (hq : 0<q) (sm : M ≤ 2^k) (sq : q ≤ 2^b) (x y : E M) :
    Limits (Digits.table (orders M)) (encode q x) (encode q y) (b+b+2*k) := by
  apply safe _ _ ((rank_bound hm).trans sm) (encode_narrow hq sq x) (encode_narrow hq sq y)
  rw [Digits.table_eq]
  exact fun i j l => structure_constant i j l

theorem sum_safe (hq : 0<q) (sq : q ≤ 2^b) (x y : E M) (i : Fin (rank (orders M))) :
    (encode q x i + encode q y i).natAbs ≤ 2^(b+1) ∧
    (-encode q x i).natAbs ≤ 2^b := by
  rw [Int.natAbs_neg,pow_succ,mul_two]
  have u := encode_narrow hq sq x i
  exact ⟨(Int.natAbs_add_le ..).trans (Nat.add_le_add u (encode_narrow hq sq y i)),u⟩

theorem residual_safe (hm : 0<M) (hq : 0<q) (sm : M ≤ 2^k) (sq : q ≤ 2^b)
    (x y : E M) :
    narrow (product (Digits.table (orders M)) (encode q x) (encode q y)) (b+b+2*k) := by
  intro i
  rw [product,save_eq]
  exact (product_safe hm hq sm sq x y).right i _ (List.Sublist.refl _)

theorem multiply (hm : 0<M) (hq : 0<q) (sm : M ≤ 2^k) (sq : q ≤ 2^b)
    (x y : E M) :
    let T := Digits.table (orders M)
    let u := encode q x
    let v := encode q y
    times q T u v = encode q (x*y) ∧
    narrow (times q T u v) b ∧
    Limits T u v (b+b+2*k) ∧ narrow (product T u v) (b+b+2*k) ∧
    price b k T u v = ceiling (rank (orders M)) b k := by
  refine ⟨times_eq _ _ _,?_,product_safe hm hq sm sq x y,
    residual_safe hm hq sm sq x y,price_eq ..⟩
  rw [times_eq]
  exact encode_narrow hq sq _

end Modular
end ThinMatmul.IntegralAlgebra
