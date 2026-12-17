import OuterTable

/-! Charge the placement table for each block, including all
spectators. Constructing the local number and computing its final
destination are separate traversals of the same schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Initial.Replay
open Cascade.Compile (Poly)
open PackedBranch (Job Dots Shapes Plan)
open LiveCap Inventory
open WindowPower SpareCopies
variable {n t L D N m s d : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
    {V : PackedBranch.Dots} {jobs : List PackedBranch.Job} {F G : PackedBranch.Shapes s} {q : PackedBranch.Plan s jobs F G}
    (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain)


open ChainRows.Prefix.Outer (boardPrice boardPrice_mono boardPrice_poly)

def rowTotal :=
  let v := (Ports.inputs b).slots.size
  ((logPath hm hn z b.path.built.path).map (fun _ => boardPrice n v)).sum

def rowLimit (L D N : ℕ) := 4*(8*N)*(2*(8*N)) *
  boardPrice (8*N) (viewBase (scaleCost L) D (8*N))

theorem rowLimit_poly (L D : ℕ) : Poly (rowLimit L D) := by
  have t := (Poly.constant 8).mul Poly.linear
  exact (((Poly.constant _).mul t).mul ((Poly.constant _).mul t)).mul
    (boardPrice_poly t (basePrice_poly _ _))

theorem row_path_charge (room : 2^(n*d) ≤ 8*N)
    (sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N)) :
    rowTotal hm b ≤ rowLimit L D N := by
  let v := (Ports.inputs b).slots.size
  let l := logPath hm hn z b.path.built.path
  have total : (l.map (fun _ => boardPrice n v)).sum ≤ l.length * boardPrice n v := by
    rw [List.map_const',List.sum_replicate,smul_eq_mul]
  have dn : n*d ≤ 8*N := Nat.lt_two_pow_self.le.trans room
  have h : 0 < n := by omega
  have hd : 0 < d := (Nat.mul_pos (Nat.mul_pos h (Nat.two_pow_pos _))
    (Population.ell_pos n)).trans_le b.path.built.hd
  have le := (Nat.le_mul_of_pos_right n hd).trans dn
  refine total.trans (Nat.mul_le_mul ((length_path hm hn z b.path).trans ?_)
    (boardPrice_mono le sz))
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left d h).trans dn))
    (Nat.mul_le_mul_left _ le)

namespace Paid
open private page_small viewOf from WindowReceipt
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def rowBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := route hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  rowTotal R.1 b

include deg in
theorem rowBill_le : h.rowBill hl j a i ≤ rowLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := route hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have slots : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  exact row_path_charge R.1 b (page_budget h.large a) slots
end Paid
end ThinMatmul.BudgetTransfer.Flat

