import GrowSchedulePlan

/-! After the first half-length root, the general suffix recursion
always selects half of the remaining budget. -/
set_option autoImplicit false
namespace ThinMatmul.Border.Grow.Half
variable {d s w n : ℕ}

/-- Repeatedly take half of the remaining budget down to the seed scale. -/
def halves (d w : ℕ) : List ℕ :=
  if _h : 2≤d ∧ d≤w then w/2 :: halves d (w-w/2) else []
termination_by w
decreasing_by omega

theorem suffix_halves {d s w : ℕ} (hd : 2≤d) (hw : w≤d+s) :
    plan d s w = halves d w := by
  rw [halves]
  by_cases h : d≤w
  · have stage : Flex.n d s w = w/2 := min_eq_right (by omega)
    have rest := suffix_halves (s:=s+w/2) (w:=w-w/2) hd (by omega)
    rw [dite_eq_left ⟨hd,h⟩,plan.cons hd h,stage,rest]
  · rw [dite_eq_right (by omega),plan.nil (by omega)]
termination_by w
decreasing_by omega

theorem all_halves (hd : 2≤d) (hw : d≤w) (hn : n=w/2) :
    n :: plan d n (w-n) = halves d w := by
  rw [halves,dite_eq_left ⟨hd,hw⟩,hn,suffix_halves hd (by omega)]

end ThinMatmul.Border.Grow.Half
