import SeedPaid
import SeedRelay

/-! The executable route is shared between all ports in a payload. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralAlgebra.Initial SmoothOrders SingleRun ShortListScale IntegerChoice
open PackedBranch.Parallel (Flow)
open RunLoans (final tiltBits)
variable {n d L m p : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}

def View.exportAt {I x y k m : ℕ} (x' y' k' : ℕ) (ex : x' = x) (ey : y' = y) (ek : k' = k)
    (w : View I x y k m) : Data I x y k m :=
  let w' : View I x' y' k' m := cast (by rw [ex,ey,ek]) w
  cast (by rw [ex,ey,ek]) w'.extract

theorem View.export_eq {I x y k m : ℕ} (x' y' k' : ℕ) (ex : x' = x) (ey : y' = y) (ek : k' = k)
    (w : View I x y k m) : View.exportAt x' y' k' ex ey ek w = w.extract := by
  subst x' y' k'
  rfl

variable (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j) (i : choices n)

abbrev plan := route hl hd hu g
abbrev code := reserve hd hu (script hn d j) hn i
noncomputable abbrev crop :=
  Flow.Crop.reader (LiveCap.Inventory.select (code (j:=j) (hn:=hn) hd hu i).1 hn
    (Adaptive.zero (binary j n n)))

abbrev Kits :=
  Body (plan hl hd hu g) (code hd hu i) (crop hd hu i) (scaleCost L) ×
    Start (plan hl hd hu g) (code hd hu i) (scaleCost L)

include hl hd hu g i in
theorem room : width n ≤ n^(scaleCost L) := by
  have g' := (plan hl hd hu g).path.built
  let a := script hn d j
  exact (final_cost (L:=L) a hn (by simp) g'.hd hu
    (show 110 ≤ scaleCost L by unfold scaleCost;omega) (code (j:=j) (hn:=hn) hd hu i)).1

def render (u : Kits hl hd hu g i) :
    Data (actualCopies L (script hn d j)) (final L (script hn d j) 1)
      (final L (script hn d j) 2) (final L (script hn d j) 0) (IntegralPlain.chosen (script hn d j) i) :=
  let a := script hn d j
  let pick : Flow.Crop.Selector (K (code (hn:=hn) (j:=j) hd hu i).1) := LiveCap.Inventory.select (code (j:=j) (hn:=hn) hd hu i).1 hn (Adaptive.zero (binary j n n))
  let v := relay pick u.1 u.2 (2^(tiltBits n d 0+2*Φ n)) (room hl hd hu g i)
  let r : View (actualCopies L a) (sideLength L a 1) (sideLength L a 2) (sideLength L a 0) (IntegralPlain.chosen a i) := cast (by simp only [side_eq]; rfl) v
  cast (by simp only [side_eq]; rfl) r.extract

end ThinMatmul.BudgetTransfer.Flat
