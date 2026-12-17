import GroupRefreshOccupation
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {ts : List ℝ}
def spanTime (ts : List ℝ) := (ts.map fun t => -log (1-t)).sum

theorem time_add (ts us : List ℝ) :
    spanTime (ts++us) = spanTime ts + spanTime us := by simp [spanTime]

theorem time_nonneg (ht : Ready ts) : 0 ≤ spanTime ts := by
  apply List.sum_nonneg
  intro y h
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  have e := ht x m
  exact neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))

theorem silent_prob (ht : Ready (x::ts)) :
    exp (-spanTime (x::ts)) = (1-x)*exp (-spanTime ts) := by
  have e : 0 < 1-x := by linarith [ht.head]
  rw [show spanTime (x::ts) = -log (1-x)+spanTime ts by rfl,neg_add,neg_neg,
    exp_add,exp_log e]

end
end ThinMatmul.Border.Refresh
