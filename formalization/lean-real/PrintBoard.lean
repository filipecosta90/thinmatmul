import WindowAllocate
import PrintPassive

/-! Enumerate the boards before restricting the ambient row schedule. -/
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


def imageRows (k : Schedule A) (t : Schedule (Carrier h r T)) :
    Schedule (Carrier h r (A × T)) where
  entries := (k.pair t).entries.map fun z => (z.2.1,z.1,z.2.2)
  covers z := List.mem_map.mpr ⟨(z.2.1,z.1,z.2.2),(k.pair t).covers _,rfl⟩

def findRows [DecidableEq S] (t : Schedule T) (s : Schedule S) (p : T ↪ S) : Schedule T where
  entries := s.entries.filterMap (Ribbon.find t p)
  covers i := List.mem_filterMap.mpr ⟨p i,s.covers _,by rw [Ribbon.find_eq]; exact locate_at p i⟩

theorem findRows_eq [DecidableEq S] (t : Schedule T) (s : Schedule S) (p : T ↪ S) :
    findRows t s p = pull s p := by
  have e : Ribbon.find t p = locate p := funext (Ribbon.find_eq t p)
  simp only [findRows,pull,e]

def cellRows (H : ℕ) (sa : Schedule A) (xs : List X) : Schedule (Cells H A xs) :=
  (Schedule.fin H).pair (sa.pair ⟨xs.attach,fun _ => List.mem_attach ..⟩)
def inBoard (hr : r ≤ reserve n D) (p : A → History l) (e : Entries p xs ys)
    (q : Cells (padded n D) A xs ↪ S) :=
  ((entry hr p e).trans (expand (radius n) r)).trans ((fit hr).trans q)

end ThinMatmul.ChainRows.Prefix.Machine.Space
