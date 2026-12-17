import RawQuery

/-! Uniform bound on the three lists of generated operands. -/
set_option autoImplicit false
namespace ThinMatmul.BudgetTransfer
open WireNames Transpose GroupedRect.Combine GroupedCopies IntegralList RawPort
open Cascade.Compile (Poly)

variable {K : Type} [Lean.Grind.CommRing K] {I x y k r e u v z t a b : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
variable {F : ListForm K (Target I x y k) r e} {B : Batch F u v}

def portLimit (z a b : ℕ) :=
  (2*z + z*z*(z*(z*z)+z)+z+z*(z*z)+6)*(2*(a+b)+8)

theorem portLimit_poly {f g h : ℕ → ℕ} (p : Poly f) (q : Poly g) (r : Poly h) :
    Poly (fun i => portLimit (f i) (g i) (h i)) := by
  have t := p.mul (p.mul p)
  exact ((((((Poly.constant 2).mul p).add ((p.mul p).mul (t.add p))).add p).add t).add
    (Poly.constant 6)).mul (((Poly.constant 2).mul (q.add r)).add (Poly.constant 8))

omit [Lean.Grind.CommRing K] in
private theorem ports {X Y : Type} [Fintype Y] (P : Network K X Y) :
    P.outputs.size ≤ Fintype.card Y := by
  classical
  unfold Schedule.size
  rw [← List.toFinset_card_of_nodup P.outDistinct]
  exact Finset.card_le_univ _

def portCost (l : RawCode B.first a) (w : RawCode B.right b) (o : RawCode B.decode b)
    (ls : Lists B.first a) (ws : Lists B.right b) (os : Lists B.decode b) :=
  l.price ls+w.price ws+o.price os

theorem portCost_le (l : RawCode B.first a) (w : RawCode B.right b) (o : RawCode B.decode b)
    (ls : Lists B.first a) (ws : Lists B.right b) (os : Lists B.decode b)
    (hi : I ≤ z) (hx : x ≤ z) (hy : y ≤ z) (hk : k ≤ z)
    (hu : u ≤ z) (hv : v ≤ z) (hr : r ≤ z) (he : e ≤ z)
    (raw : streamSize B ≤ z) :
    portCost l w o ls ws os ≤ portLimit z a b := by
  have i := ports B.first
  have j := ports B.right
  have h := ports B.decode
  simp only [GroupedRect.Combine.Keys,GroupedRect.Combine.Block,FiniteFormula.Grid,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at i j h
  have ii : B.first.outputs.size ≤ z*z*(z*(z*z)+z) := i.trans (by gcongr)
  have ll : B.decode.outputs.size ≤ z*(z*z) := h.trans (by gcongr)
  have jj := j.trans hr
  unfold streamSize at raw
  have fee {X Y : Type} {P : Network K X Y} {d : ℕ} (g : RawCode P d) (lst : Lists P d) (le : d ≤ a+b) :
      g.price lst ≤ (P.inputs.size+2*P.gates.length+P.outputs.size+2)*(2*(a+b)+8) :=
    (g.price_le lst).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _))
  refine (Nat.add_le_add (Nat.add_le_add (fee l ls (by omega)) (fee w ws (by omega)))
    (fee o os (by omega))).trans ?_
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end ThinMatmul.BudgetTransfer
