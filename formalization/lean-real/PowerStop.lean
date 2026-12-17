import PowerProjection
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra StoppedList
open Cascade.Compile WindowPower RationalStop.Integer
variable {n q d C t k I x y N D m : ℕ}
set_option maxHeartbeats 700000

theorem pad_room (p : WideList.Parameters n (Φ n) q t d)
    (sm : 2^q ≤ N) {r : ℕ} (growth : (r:ℝ) ≤ Real.exp ((C:ℝ)*Φ n)) :
    r^t ≤ N^(4*C) := by
  have one : Real.exp 1 ≤ 4 := by
    have low := Real.add_one_le_exp (-(1/2:ℝ))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at low
    norm_num at low
    have eq : Real.exp 1 = Real.exp (1/2)*Real.exp (1/2) := by rw [← Real.exp_add];norm_num
    rw [eq]
    nlinarith [Real.exp_pos (1/2)]
  have le : r ≤ 2^(2*(C*Φ n)) := by
    have g := Nat.cast_le (α:=ℝ) (m:=r) (n:=2^(2*(C*Φ n)))
    apply g.mp
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    apply growth.trans
    have e := pow_le_pow_left₀ (Real.exp_pos _).le one (C*Φ n)
    rw [← Real.exp_nat_mul,mul_one,Nat.cast_mul] at e
    exact e.trans_eq (by norm_num)
  have s := p.phi_cost
  have len : ScanCost.cutoff q n ≤ q :=
    (ScanCost.cutoff_le_iff p.positive.1).mpr (Nat.le_mul_of_pos_right _ p.positive.1)
  have lim : t*Φ n ≤ 2*q := by have := p.many;omega
  refine (Nat.pow_le_pow_left le t).trans (le_trans ?_ (Nat.pow_le_pow_left sm _))
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_left (2*C) lim]

theorem Data.slots_room (a : Data I x y k m) (v : a.Valid n d C)
    (p : WideList.Parameters n (Φ n) q t d) (sm : 2^q ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    (FixedTests.base a.layout.slots)^t ≤ N^(D+(D+D)+4*C+1) := by
  have low := (Nat.two_pow_pos _).trans_le sm
  have h := Nat.mul_le_mul (Nat.mul_le_mul sizes.1 (Nat.mul_le_mul sizes.2.1 sizes.2.2))
    (pad_room p sm v.growth)
  have ht : t ≤ q := by
    have := Nat.mul_le_mul_left t p.pos
    have := p.shapes.2.2.2.2.1
    omega
  unfold FixedTests.base
  rcases le_total 2 a.layout.slots.size with l|l
  · rw [max_eq_right l]
    refine (Nat.pow_le_pow_left (v.pad.trans (Nat.mul_le_mul_right _ v.fits)) t).trans ?_
    rw [mul_pow,mul_pow,mul_pow]
    refine h.trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right low (by omega)
  rw [max_eq_left l]
  exact ((Nat.pow_le_pow_right (by decide) ht).trans sm).trans (Nat.le_self_pow (by omega) _)

theorem band_count {S : Type} (l : List (Band S ℝ)) : l.length ≤ WindowPower.budget l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,WindowPower.budget,List.map_cons,List.sum_cons,add_comm]
    exact Nat.add_le_add a.positive ih

theorem Data.interval_bounds (a : Data I x y k m) (v : a.Valid n d C) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (le : n ≤ N) :
    a.bs.length ≤ C*N ∧ WindowPower.visits a.bs ≤ N^(3*C+2) := by
  have b := (band_count a.bands).trans ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans v.weight)
  have h := visit_bound hn hc a.bands v.last v.steps v.weight
  have eq : WindowPower.visits a.bands = WindowPower.visits a.bs := by
    simp only [WindowPower.visits,bands,List.map_map]
    rfl
  rw [eq] at h
  simp only [bands,List.length_map] at b
  exact ⟨b.trans (Nat.mul_le_mul_left C le),h.trans (Nat.pow_le_pow_left le _)⟩

end ThinMatmul.BudgetTransfer.Flat
