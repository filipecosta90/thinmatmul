import RawTotal
import PowerJoined

/-! Uniform charges for generating operands, writing their names, projecting all three
algebra networks, numbering the resulting registers and producing the
exact frame. The layouts and the numerical upper bound occur in the
accounting only. The selected arithmetic program stays unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders IntegralPlain
open WordRAM.Flat.Registers Cascade.Compile
variable {n q C d t L u v D N b : ℕ} {ρ : ℝ}

noncomputable def scanBound (C D N : ℕ) :=
  N^3000*(namesLimit C D N+operandReserve C D N) + connectBound C D N

theorem scan_poly (C D : ℕ) : Poly (scanBound C D) :=
  ((Poly.linear.power 3000).mul ((namesLimit_poly C D).add (operandReserve_poly C D))).add (connect_poly C D)

def Entry.scanReceipt (E : Entry n) (h : E.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v)
    (short : ∀ j, (E.cell j).2.u ≤ regBound C D N ∧ (E.cell j).2.v ≤ regBound C D N) :
    {price : ℕ // price ≤ scanBound C D N} := by
  have sizes := E.base_power h hn hc hk lo hi p deg room
  let names := fun j => (E.cell j).2.supply hn hc p h.fits (E.modulus_le h hn p j)
    (h.data j) arrays room hu hv sizes (short j).1 (short j).2
  have bounded (j : choices n) : NamedRaw.cost (names j) ≤ namesLimit C D N :=
    (E.cell j).2.rendered hn hc p h.fits (E.modulus_le h hn p j)
      (h.data j) arrays room hu hv sizes (short j).1 (short j).2
  let wires := E.joined h hn hc hk lo hi p deg room hu hv arrays short names
  let num := E.wired h hn hc p arrays
  let src := fun j => (E.cell j).2.receipt hn hc p h.fits (E.modulus_le h hn p j)
    (h.data j) arrays room hu hv sizes (short j).1 (short j).2
  let total := ∑ j : choices n, (NamedRaw.cost (names j)+(src j).val)
  have full : total ≤ N^3000*(namesLimit C D N+operandReserve C D N) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (common_limit (C:=C) hn p.many
      (guarded_power p room).1).1)
    refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => Nat.add_le_add (bounded j) (src j).property)) ?_
    simp
  exact ⟨total+wires.val.visits num,Nat.add_le_add full wires.property.2⟩

def scanReceipt (r : Catalog n C L ρ) (large : Φ n ≤ q)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v) :
    {price : ℕ // price ≤ scanBound C D N} :=
  let i := Book.select r.large q large
  let h := flatten_valid r
  let p := parameters r.large large
  ((flatten r).row i).scanReceipt (h.rows i) h.large h.time h.reserve h.lo h.hi p
    deg room hu hv arrays (short_row r i p deg room)

end ThinMatmul.BudgetTransfer.Flat

