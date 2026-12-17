import TiltDirectJoint
import TiltDirectGcd

/-! Compute the scaled integral combination directly in table order.
All powers are issued by sequential multiplication. The two extra
passes for extracting and scaling exponents, and the final coefficient
traversal, each see one entry per stored prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders
open Cascade.Compile (Poly)
variable {n q t d C M D N L : ℕ} {ρ : ℝ}

namespace Entry
variable (e : Entry n)

def pairs (t : ℕ) := e.table.entries.map fun c => (c.1,c.2.exponent*t)

theorem in_order {A B : Type} [DecidableEq A] (s : Schedule A) (nd : s.entries.Nodup)
    (u : Table s.size B) : u.entries = s.entries.map (get s u) := by
  apply List.ext_getElem
  · rw [List.length_map,u.len];rfl
  intro i hi hj
  have lt : i < s.entries.length := by simpa using hj
  rw [List.getElem_map]
  unfold get Table.read addr
  congr 1
  exact (nd.idxOf_getElem i lt).symm

theorem stored : e.table.entries = (indices n).map e.cell :=
  in_order (primes n) (by change (indices n).Nodup;exact Finset.sort_nodup _ _) e.table

theorem pairs_eq (t : ℕ) :
    e.pairs t = (indices n).map (fun j => (e.modulus j,e.powers t j)) := by
  rw [pairs,e.stored,List.map_map];rfl

def calculate (t : ℕ) : List ℤ × ℕ :=
  let w := e.pairs t
  let xs := w.map (fun x => x.1 ^ x.2)
  let j := Joint.backward xs
  (Joint.shrink xs j.2.1, (w.map Prod.snd).sum + 4*j.2.2 + (2*w.length^2 + 5*w.length))

theorem calculate_eq (t : ℕ) :
    e.calculate t = ((indices n).map (Select.coefficients e.modulus (e.powers t)), e.operations t) := by
  have nd : (indices n).Nodup := Finset.sort_nodup _ _
  have total : ((indices n).map (e.powers t)).sum = ∑ i, e.powers t i := by
    rw [← List.sum_toFinset _ nd]
    simp [indices]
  unfold calculate
  dsimp only
  rw [e.pairs_eq,List.map_map,List.map_map,List.length_map]
  change (Joint.shrink ((indices n).map (e.multipliers t))
      (Joint.backward ((indices n).map (e.multipliers t))).2.1,
    ((indices n).map (e.powers t)).sum +
    4*(Joint.backward ((indices n).map (e.multipliers t))).2.2 +
    (2*(indices n).length^2 + 5*(indices n).length)) = _
  rw [Joint.back _ _ nd,Joint.reduce,total,show (indices n).length = (choices n).card by simp [indices]]
  rfl

theorem calculate_wide (h : e.WideValid d C L M ρ) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hp : 1 ≤ M) (p : WideList.Parameters n (Φ n) q t d) :
    let exp := fun j => ((e.cell j).2.wideSourceCode hn hm hp p h.fits (h.data j)).1.exponent
    (e.calculate t).1 = (indices n).map (Select.coefficients e.modulus exp) ∧
      ∑ i, ((e.modulus i ^ exp i : ℕ):ℤ) * Select.coefficients e.modulus exp i = 1 := by
  intro exp
  have hex : exp = e.powers t := rfl
  rw [hex,e.calculate_eq]
  refine ⟨rfl,?_⟩
  obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
  rw [eq]
  exact ((order_code a hn hm (roots p).1 (roots p).2).2.2.2 (e.powers t)
    (bitCap n C*t) (fun i => Nat.mul_le_mul_right _ (h.data i).scale)).1

def bezoutBill (C t : ℕ) :=
  ((e.calculate t).2 + 3*(e.pairs t).length) * (combineBits n (multiplierBits n C t))^2

theorem bill (t C : ℕ) : e.bezoutBill C t ≤ 2*e.coefficientFee C t := by
  rw [bezoutBill,e.calculate_eq,e.pairs_eq,List.length_map,coefficientFee,← mul_assoc]
  apply Nat.mul_le_mul_right
  simp only [operations,fixedOps]
  have len : (indices n).length = (choices n).card := by simp [indices]
  omega
end Entry

def directBezoutLimit (C _D N : ℕ) := 2 * combCap C N

theorem directBezoutLimit_poly (C D : ℕ) : Poly (directBezoutLimit C D) :=
  (Poly.constant 2).mul (combCap_poly C)

theorem directBezoutLimit_eight (C D : ℕ) : Poly (fun N => directBezoutLimit C D (8*N)) := by
  obtain ⟨p,h⟩ := directBezoutLimit_poly C D
  obtain ⟨r,g⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 2)).power p)
  exact ⟨r,fun N => (h (8*N)).trans (g N)⟩

namespace Tilt.Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) (M : ℕ) (hm : M^2 ≤ n)

def directBezout (_hp : 1 ≤ M) (q : ℕ) (hq : Φ n ≤ q) (u v : ℕ) (_room : q ≤ u*v) :=
  let p := parameters h.large hq
  let e := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  e.val.bezoutBill (scaleCost L) (copies n q)

theorem directBezout_le (hp : 1 ≤ M) (q : ℕ) (hq : Φ n ≤ q)
    (u v : ℕ) (room : q ≤ u*v) (_deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (guard : 2^(n*q) ≤ 8*N) (_hu : u ≤ 8*N) (_hv : v ≤ 8*N) :
    h.directBezout hl j M hm hp q hq u v room ≤ directBezoutLimit (scaleCost L) D (8*N) := by
  let p := parameters h.large hq
  let e := h.entry hl j M hm _ p.shapes.1 p.shapes.2.1
  exact (e.val.bill _ _).trans (Nat.mul_le_mul_left _
    (e.val.wide_uniform_coefficients e.property h.large hm p guard))
end Tilt.Paid
end ThinMatmul.BudgetTransfer.Flat
