import GroupRefreshTarget

/-! The occupation clock is measured in natural time, at the left
endpoint of each step. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Refresh

def occupation (i : Fin 3) := tally (fun o _ t _ => if o = i then -Real.log (1-t) else 0)

@[simp] theorem occupation_nil (i o : Fin 3) (w : Path) : occupation i [] o w = 0 := rfl

theorem occupation_cons (i o j : Fin 3) (t : ℝ) (ts : List ℝ) (b : Bool) (w : Path) :
    occupation i (t::ts) o ((j,b)::w) =
      (if o = i then -Real.log (1-t) else 0)+occupation i ts (if b then j else o) w := rfl

open scoped Classical in
def onTime (z : Fin 3 → ℝ) (n : ℕ) (ts : List ℝ) (o : Fin 3) (w : Path) : ℝ :=
  if ∀ i, |occupation i ts o w - ((n:ℝ)*Real.log 2)*z i| ≤ 30 then 1 else 0

end ThinMatmul.Border.Refresh
