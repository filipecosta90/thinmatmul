import RawStreams

/-! Receipts for every retained prime at a guarded power.
Every port list, gate list and operand is generated before projection.
The encoder setup is paid once per retained prime and power. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5500
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders RawPort Cascade.Compile
variable {m n C d q D N I x y k u v t : ℕ}

def firstBudget (C D N : ℕ) := firstLimit (firstBase C D N)+200

def operandReserve (C D N : ℕ) :=
  let z := regBound C D N
  let h := firstBase C D N
  let e := Repair.encoderPrice h
  let b := portLimit z (firstBudget C D N) (vectorLimit z)
  e*e + b*probeFee h + b*probeFee z

theorem operandReserve_poly (C D : ℕ) : Poly (operandReserve C D) := by
  have z := regBound_poly C D
  have h := firstBase_poly C D
  have e := Repair.encoderPrice_poly h
  have b := portLimit_poly z ((firstLimit_poly h).add (Poly.constant 200)) (vectorLimit_poly z)
  exact ((e.mul e).add (b.mul (probe_poly h))).add (b.mul (probe_poly z))

namespace Data
variable (a : Data I x y k m)

def operands (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    OperandRun (((a.sourceCode hn hc p s size h).2 u v room).1)
      (firstBudget C D N) (vectorLimit (regBound C D N)) := by
  have hq : 0 < q := (phi_bounds hn).1.trans_le p.many
  have pu : 0 < u := Nat.pos_of_mul_pos_right (hq.trans_le room)
  have pv : 0 < v := Nat.pos_of_mul_pos_left (hq.trans_le room)
  let l := a.firstSupply hn hc p s size h room fit hu hv sizes su sv
  let y := a.vectorSupply hn hc p s size h room fit hu hv sizes su sv
  let order := l.lists pu pv (pow_pos s.copies _)
    (pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).1) _)
    (pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).2) _)
  exact ⟨l.code.widen (Nat.le_add_right _ _),y.right,y.decode,
    order.widen (Nat.le_add_left _ _),y.rightLists,y.decodeLists⟩

def receipt (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    {price : ℕ // price ≤ operandReserve C D N} := by
  let l := a.operands hn hc p s size h room fit hu hv sizes su sv
  let g := a.supply hn hc p s size h room fit hu hv sizes su sv
  let e := Repair.encoderPrice (firstBase C D N)
  obtain ⟨_,i,fx,fy,fk,uu,vv,_,_,_,_,bits,hr⟩ := a.reg_guard hn hc p s size h fit hu hv sizes su sv
  obtain ⟨extra,raw⟩ := a.raw_guard hn hc p s size h room fit hu hv sizes
  have step : l.steps ≤ portLimit (regBound C D N) (firstBudget C D N)
      (vectorLimit (regBound C D N)) :=
    portCost_le l.left l.right l.out l.ls l.rs l.os i fx fy fk uu vv hr extra raw
  have traffic := l.traffic_le g bits raw
  exact ⟨e*e + l.steps*probeFee (firstBase C D N) + l.traffic g,
    Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ step))
      (traffic.trans (Nat.mul_le_mul_right _ step))⟩

end Data
end ThinMatmul.BudgetTransfer.Flat
