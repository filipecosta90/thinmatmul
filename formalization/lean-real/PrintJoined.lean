import PrintPassive

/-! Real inclusion commutes with adjoining the spectator coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Initial (radius reserve)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open Panel (total)
open SmoothOrders (commonBits)
open Population (ell)
open MultiTensor (delta)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}
variable {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm} {a : ℕ}


variable (c : A) (k : Schedule A) (nd : k.entries.Nodup)
    (ws : List (A → WindowData (E m) n r g))
    (same : ∀ w ∈ ws, ∀ i, (w i).reset.moves = (w c).reset.moves)

def joined : List (WindowData (E m) n r (g ∘ Prod.snd : A × T → ℚ)) :=
  ws.attach.map fun w => Indexed.lift c k nd w.val (same _ w.property)

noncomputable def realFamily (w : A → WindowData (E m) n r g) := fun i => realWindow (w i)

theorem joined_eq
    (common : ∀ w ∈ ws.map realFamily, ∀ i, (w i).reset.moves = (w c).reset.moves) :
    (joined c k nd ws same).map realWindow = Passive.join c k nd (ws.map realFamily) common := by
  unfold joined Passive.join
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_attach]
    rfl

end ThinMatmul.ChainRows.Prefix.Machine.Space
