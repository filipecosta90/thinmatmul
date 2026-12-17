import ChainRouteInventory
import LiveBoard

/-! At each frame the two exposed dot ledgers advance by the same
recurrence as the two shared widths of the physical reader. -/
namespace ThinMatmul.LiveCap.Inventory
open ReaderPolicy.Shared PackedHistory
open PackedBranch (Job Layout Dots)
open PackedBranch.Parallel (Method)
open IntegralAlgebra (K)
noncomputable section
variable {m n s k : ℕ} {hm : 0 < m} {bs : List Batch} {j : Job} {V : Dots}
    {a : RunClock.Config} {e : Stamp} {es : List Stamp} {u : Method (K hm) j}

theorem advance_profile (x : Board s n k (e::es) V) (l : Layout s j)
    (h : Rank j.batch) (r : Match a e u)
    (P : Policy ℕ bs) (d : Parameters) (v : History bs) (t : ℕ) (z : Bool)
    (f : ReaderPolicy.Frame ℕ)
    (hit : ReaderPolicy.ideal P v [] t = some f)
    (batch : f.batch = j.batch)
    (roots : f.roots = l.active.roots.map Fin.val)
    (rank : (execute P v)[t]?.getD [] = (l.active.exchange h).map Fin.val)
    (digits : d t = (u.second,u.n))
    (prior : (x (if z then 2 else 1)).w = profile n s P d v t z) :
    (advance x l h r (if z then 2 else 1)).w = profile n s P d v (t+1) z := by
  rw [after_eq n l u h P d v t z f hit batch roots rank digits,← prior]
  have eq : ((if z then 2 else 1 : Fin 3) = j.batch.held) ↔
      0 ≠ j.batch.held ∧ z = axis j.batch := by
    unfold axis
    generalize j.batch.held = i
    cases z <;> fin_cases i <;> decide
  by_cases h₁ : (if z then 2 else 1 : Fin 3) = j.batch.held
  · rw [ite_eq_left (eq.mp h₁),h₁,held_advance]
    rfl
  exact (other_width x l h r _ h₁).trans (ite_eq_right (mt eq.mpr h₁)).symm

end
end ThinMatmul.LiveCap.Inventory
