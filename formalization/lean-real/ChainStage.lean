import ChainCarryActive
import GroupSizeCarry
import BodyColumns

/-!
# Compiling a group on a common array

Between the history sum and the column transforms, address a register
by a surviving quotient coordinate, a tag and a reserved Fourier wire.
At the end a wire selects just the used positions of the original array.
-/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within embed wires_all)
open MultiTensor (mem_pair)
open MultiState (Coord schedule)
open PackedBranch (allocate allocate_mem label_eq)
open PackedDigit (cross)
open Panel (total total_congr)
open IntegralAlgebra.BodyColumns (Grid)
open scoped Classical
noncomputable section
variable {m n D C P B H d b c I u v t : ℕ} {hm : 0 < m}
  {S X Y J : Type} {xs : List X} {ys : List Y} {js : List J} {s : Schedule S}
  {matrix : Bool} {w w' : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm}

abbrev BlockAddr (H : ℕ) (xs : List X) (js : List J) (R : Dimensions) (d : ℕ) :=
  Fin H × {x // x ∈ xs} × {j // j ∈ js} × Wire R d

def Stages (n D C P B : ℕ) (s : Schedule S) (matrix : Bool) (w : Limit)
    (dst : BlockAddr H xs js R d ↪ S) (q : Ports H ys S)
    (grid : Grid hm c b d A L M R cap side f)
    (stage : X → J → (Y → K hm) → Slot → K hm) : Prop :=
  ∃ code : Program hm n D C P B s matrix w,
    ∀ (v : S → K hm) (a : Fin H → Y → K hm),
      (∀ i y hy, v (atPort q i y hy) = a i y) →
      ∀ i x j z, Layer.run (raw code.fs) v (dst (i,x,j,z)) =
        grid.load (stage x.1 j.1 (a i)) z

def Columns (n D C P B : ℕ) (s : Schedule S) (matrix : Bool) (w : Limit)
    (dst : BlockAddr H xs js R d ↪ S) (grid : Grid hm c b d A L M R cap side f) : Prop :=
  ∃ code : Program hm n D C P B s matrix w,
    ∀ (v : S → K hm) i x j (data : Slot → K hm),
      (∀ z, v (dst (i,x,j,z)) = grid.load data z) →
      ∀ z, Layer.run (raw code.fs) v (dst (i,x,j,z)) =
        Layer.run (raw grid.fs) (grid.load data) z

end
end ThinMatmul.ChainRows
