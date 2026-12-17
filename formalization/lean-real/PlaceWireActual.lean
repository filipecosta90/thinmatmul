import PlaceWireCost

/-! Actual loader witnesses. The check is independent of all selected
transform lengths and of the localized coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch History)
open PackedRestriction (Slot Wire Dot Tag returning tags)
open SingleRun (Three columns radix)
open ColumnX (grid)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved needed lengthAt)
variable {n H L μ d p m : ℕ} {plain : Bool} {t : Three n d μ}
  (b : Packed L t plain) {w : needed n t.lists → ℕ}
  (R : Reserved n H (lengthAt n t.lists) p m w)
  {l : List Batch} (hl : l ∈ t.lists)

abbrev arity (n : ℕ) (l : List Batch) := SingleRun.columns (radix n) l
abbrev Port (n : ℕ) (l : List Batch) := Wire (grid n l) (arity n l)

def port (a : Fin 3) : Slot → Port n l :=
  if a = 0 then placeX b.path.built R hl
  else if a = 1 then placeY b.path.built R hl
  else placeZ b.path.built R hl

theorem actual [DecidableEq (Port n l)] (a : Fin 3) (x : History l)
    {q : Dot} (hq : q ∈ returning (arity n l) (SingleRun.right n l) a)
    {j : Tag l} (hj : j ∈ tags (radix n) l) (z : Port n l) :
    let result := run n (n^6) (n^100) x a q j z
    result.value = Recover.detect R.1 (radix n) a (port b R hl a) x q j z ∧
      result.bits ≤ cost n (n^6) (n^100) := by
  have pos : ∀ i j, j < arity n l → 0 < (padded_group R l hl).P i j := by
    intro i j hj
    obtain ⟨u,v⟩ := SingleRun.positive n l i j
    exact lt_of_lt_of_le (by unfold SingleRun.out PackedRestriction.plus;omega)
      ((padded_group R l hl).room i j hj)
  apply check R.1 pos (BodyColumns.room R hl) (padded_group R l hl).cap _ _ x hq hj z
    (length_bound b hl) ((Nat.le_add_left ..).trans (b.batch_sum hl)) rfl
  intro v
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> rfl

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
