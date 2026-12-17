import ColumnIndices
import PrintEmbed
import PrintTiming

/-! Generate both mask tables by searching the finite schedules. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Layer WindowShear BlockVariance.Reader GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}

open MultiTensor (delta)
variable {I : Type}

def inputMap [DecidableEq S] [DecidableEq T] (si : Schedule I)
    (rows : Schedule (Carrier (h+1) r T)) (p : Carrier (h+1) r T ↪ S)
    (entry : I ↪ Carrier h r T) (src : I ↪ S) (z : S) :=
  letI := Initial.Replay.addressEq h r
  (((Ribbon.find rows p z).bind (lower h r)).bind (Ribbon.find si entry)).map src

theorem inputMap_eq [DecidableEq S] [DecidableEq T] (si : Schedule I)
    (rows : Schedule (Carrier (h+1) r T)) (p : Carrier (h+1) r T ↪ S)
    (entry : I ↪ Carrier h r T) (src : I ↪ S) :
    inputMap si rows p entry src = mask p entry src := by
  funext z
  simp only [inputMap,mask,Ribbon.find_eq]

def outputMap [DecidableEq S] (sx : Schedule X) (dst : X ↪ S)
    (p : Carrier (h+1) r T ↪ S) (o : X → Carrier h r T) (z : S) :=
  (Ribbon.find sx dst z).map fun x => p (expand h r (o x))

theorem outputMap_eq [DecidableEq S] (sx : Schedule X) (dst : X ↪ S)
    (p : Carrier (h+1) r T ↪ S) (o : X → Carrier h r T) :
    outputMap sx dst p o = fun z => (locate dst z).map fun x => p (expand h r (o x)) := by
  funext z
  rw [outputMap,Ribbon.find_eq]

end ThinMatmul.ChainRows.Prefix.Machine.Space
