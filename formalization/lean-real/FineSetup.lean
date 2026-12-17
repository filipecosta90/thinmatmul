import FineCapacity
import LateChunks
import Toss

/-! Exact interval count and order for the paired schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Fine
open Real
open Paired
variable {g : Chunks} {j : ℕ}

theorem expenditure (e : ∀ d ∈ g, d.2 = j) : spent g = g.length*j := by
  induction g with
  | nil => simp [spent]
  | cons b g ih =>
    have k := ih (fun d h => e d (List.mem_cons_of_mem _ h))
    simp only [spent,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at k ⊢
    rw [e b List.mem_cons_self,k,add_comm]

theorem schedule_eq (n : ℕ) (z : Dyadic.Pair → Bool) :
    (ActualGains.choices z (Tail.Toss.wide n)).map Prod.fst =
      Dyadic.times ℝ (Tail.Toss.wide n) := by
  rw [ActualGains.choices,List.map_map]
  rfl

end ThinMatmul.Border.Fine
