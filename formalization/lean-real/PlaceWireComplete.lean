import PlaceWirePages
import PlaceWireOrder
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5600
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch History)
open PackedRestriction (Slot Wire Dot Tag tags)
open MultiState (Coord schedule)
open SingleRun (Three radix)
open ColumnX (grid)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved needed lengthAt)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
variable {n H L μ d p m I U V s : ℕ} {plain : Bool} {t : Three n d μ}
  (b : Packed L t plain) {w : needed n t.lists → ℕ}
  (R : Reserved n H (lengthAt n t.lists) p m w)
open PackedBranch (Job Group Shapes batches)
open PackedFourier (loan)
open Cascade.Compile (Poly)
variable {bs : List (List Job)} {F G : Shapes s}
  {g : Group s (n^50) bs (loan s n) F G}


private theorem expenses {x y z w u v r t a b : ℕ}
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ a+w) (hw : w ≤ 3*r+4*b)
    (hu : u ≤ r) (hv : v ≤ r) (ht : t ≤ r) :
    x+y+z+u+v+t ≤ 5*(3*r+a+b) := by omega

include R in
/-- Sum of prefix generation, terminal input selections, complete
order generation, and construction of the three row schedules. The
lane schedule is taken as input. -/
theorem complete [DecidableEq (Port n (batches bs))]
    (seen : Occurs g b.path.built.path)
    (hl : batches bs ∈ t.lists) (pos : 0 < SingleRun.issued n I (batches bs))
    (u J A B : ℕ) (a : Fin 3) (f q : Fin s → ℕ)
    (hx : 0 < (schedule I A B q).length) (hy : 0 < (schedule J U V f).length)
    (hz : 0 < (targets n (batches bs) a J U V f).length)
    [DecidableEq (Coord J U V s)] :
    let l := batches bs
    let xs := schedule I A B q
    let ys := schedule J U V f
    let zs := targets n l a J U V f
    let fee := rankFee l.length zs.length (readFee n zs.length.log2)
    let p := fun k : School n u l => (selector a J U V f k).value
    let result := generate bs (lanes n u l) p fee
    let c := orders n u l a J U V f
    let w := totals (choose a f) c.entries
    let v := fullOrder n u l a J U V f fee
    let pz := prepare (J*(PackedHistory.all l).length)
       (U*(PackedRestriction.box (SingleRun.right n l (a+2)) (arity n l)).length)
       (V*(PackedRestriction.box (SingleRun.right n l (a+1)) (arity n l)).length) f
    result.bits + w.bits + v.bits + (prepare I A B q).bits + (prepare J U V f).bits +
      pz.bits ≤ 5*single n I u s xs.length ys.length zs.length l := by
  let l := batches bs
  let X := (schedule I A B q).length
  let Y := (schedule J U V f).length
  let Z := (targets n l a J U V f).length
  have pre := (group b R seen hl pos u J U V a f).2.2
  have lookup := (selections (J:=J) (U:=U) (V:=V) b R hl pos u a f).2
  have ord := full_order_cost b hl pos u a J U V f
  have pair := pair_le (n:=n) (l:=l) (u:=u) (I:=I) (X:=X) (Z:=Z) hy s
  have first := prepare_le hx (show X ≤ X+Y+Z by omega)
  have middle := prepare_le hy (show Y ≤ X+Y+Z by omega)
  have last := prepare_le (f:=f) hz (show Z ≤ X+Y+Z by omega)
  exact expenses pre lookup ord pair first middle last

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost

namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Cascade.Compile
variable {n N L t D : ℕ}

def lookupLimit (L D N : ℕ) := 5*wireLimit L D N

theorem lookupLimit_poly (L D : ℕ) : Poly (lookupLimit L D) :=
  (Poly.constant 5).mul (wireLimit_poly L D)

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))

noncomputable def lookups (N : ℕ) : Price n t N :=
  fun j a i => 5*h.wires hl N j a i

include deg in
theorem lookups_le (N : ℕ) : (h.lookups hl N).total ≤ volumeFee (lookupLimit L D) N :=
  Price.bounded _ h.large fun j a i => Nat.mul_le_mul_left 5 (h.wires_page hl deg j a i)

end Paid
end ThinMatmul.BudgetTransfer.Flat
