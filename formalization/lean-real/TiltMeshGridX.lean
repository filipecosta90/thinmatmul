import WindowActual
import WindowColumns
import WindowAssemble
import WindowLoader
import StraightActive
import TiltMeshGroup
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3800
namespace ThinMatmul.ChainRows.Explicit
open IntegralAlgebra
open IntegralAlgebra.BodyColumns
open IntegralAlgebra.BodyColumns.Ready (Room valid)
open PackedRestriction (Row Slot Eval Dimensions Wire)
open PackedReserve (Within embed)
open PackedFourier (Table forward backward)
variable {m C b d : ℕ} {hm : 0 < m} {U : Type}
  {P A L R : Dimensions} {ok : U → Prop} {q : Table (K hm) P d}


variable (r : Ready hm C b P d q) (v : Digits hm q) (e : BodyColumns.Ready.Room A L P d)
def X : Action hm C b (d+(d+d)) (0+(d+0)) (valid d A L 0) q.atX :=
  ((readCols r v 0 Prod.fst (e.first 0) d le_rfl).join
    ((inverseCols r v 1 (fun x => x.2.2) (e.third 0) d le_rfl).join
      (readCols r v 2 (fun x => x.2.1) (e.second 0) d le_rfl))).adapt id
        (fun _ h => h) (by intros; unfold Table.atX; simp only [id]; grind)

theorem X_place (z : Slot) : (X r v e).place z = (r.X e).place z := by
  simp only [X,Ready.X,Action.adapt,Action.join,id,readPlace,inversePlace]

variable (cap : Within d P R)
def gridX : Grid hm C b d A L P R cap 0 q.atX :=
  project cap (X r v e) (by omega) (by omega) (by
    intro x hx y hy eq
    rw [X_place,X_place] at eq
    exact r.X_inj e hx hy eq)

end ThinMatmul.ChainRows.Explicit

namespace ThinMatmul.Aspect.Scale.Engine
open ChainRows IntegralAlgebra SmoothOrders
open PackedHistory (Batch)
variable {n m p H : ℕ} {gs : SingleRun.Lists} {w : needed n gs → ℕ}
  (res : Reserved n H (lengthAt n gs) p m w)
  {l : List Batch} (hl : l ∈ gs)

def actualDigits : Explicit.Digits res.1 (padded_group res l hl).q := by
  intro i j h
  have spec := cap_order res (t:=SingleRun.out n l i j) (by
    by_cases e : SingleRun.out n l i j = 1
    · exact .inr e
    · exact .inl (by simp [needed,e,call_length hl i h]))
  have pos : 0 < paddedAt w (SingleRun.out n l i j) := by
    obtain ⟨u,v⟩ := SingleRun.positive n l i j
    exact lt_of_lt_of_le (by unfold SingleRun.out PackedRestriction.plus;omega) spec.1
  refine ⟨SmoothOrders.shortParts res.1 pos spec.2.2,?_⟩
  simp only [padded_group,table,dite_eq_left h,digits]


end ThinMatmul.Aspect.Scale.Engine
